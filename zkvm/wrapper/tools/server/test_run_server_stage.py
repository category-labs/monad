"""Tiny Linux process/lock checks; no prover, build, or benchmark is launched."""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

if sys.platform.startswith("linux"):
    import fcntl

RECORDER = Path(__file__).with_name("run_server_stage.py").resolve()


@unittest.skipUnless(sys.platform.startswith("linux"), "Linux process/flock checks")
class ServerStageTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="server-stage-test-")
        self.root = Path(self.temp.name).resolve()
        self.environment = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
        self.children = []
        self.release_files = [self.root / "release"]

    def tearDown(self):
        for path in self.release_files:
            path.touch()
        for process in self.children:
            if process.poll() is None:
                process.send_signal(signal.SIGTERM)
                try:
                    process.communicate(timeout=7)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.communicate(timeout=2)
        self.temp.cleanup()

    def start(self, label, code):
        process = subprocess.Popen([sys.executable, "-B", str(RECORDER),
                "--receipt", str(self.root / label), "--cwd", str(self.root),
                "--lock-file", str(self.root / "server-stage.lock"),
                "--", sys.executable, "-c", code], env=self.environment,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.children.append(process)
        return process

    def await_path(self, path, process):
        deadline = time.monotonic() + 5
        while not path.exists():
            if process.poll() is not None:
                self.fail(f"recorder exited early: {process.communicate()}")
            if time.monotonic() > deadline:
                self.fail(f"timed out waiting for {path}")
            time.sleep(0.02)

    def lock_available(self):
        path = self.root / "server-stage.lock"
        with path.open("a+b") as stream:
            try:
                fcntl.flock(stream.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return False
            return True

    def check_receipt(self, label, expected_status, expected_code):
        root = self.root / label
        result = json.loads((root / "result.json").read_text())
        self.assertEqual(result["status"], expected_status)
        self.assertEqual(result["exit_status"], expected_code)
        for name, record in result["files"].items():
            data = (root / name).read_bytes()
            self.assertEqual(len(data), record["bytes"])
            self.assertEqual(hashlib.sha256(data).hexdigest(), record["sha256"])
        self.assertFalse((root / "FAILED.json").exists())

    def test_normal_completion_and_inherited_descriptor(self):
        process = self.start("normal", "import os; os.fstat(int(os.environ['ZISK_SERVER_LOCK_FD'])); print('fd inherited')")
        stdout, stderr = process.communicate(timeout=5)
        self.assertEqual(process.returncode, 0, (stdout, stderr))
        self.check_receipt("normal", "completed", 0)
        self.assertTrue(self.lock_available())
        before = (self.root / "normal/result.json").read_bytes()
        repeated = self.start("normal", "raise SystemExit('must not execute')")
        repeated.communicate(timeout=5)
        self.assertNotEqual(repeated.returncode, 0)
        self.assertEqual((self.root / "normal/result.json").read_bytes(), before)

    def test_busy_rejection_and_sigkill_recorder_keeps_child_lock(self):
        code = ("import os,pathlib,time; os.fstat(int(os.environ['ZISK_SERVER_LOCK_FD'])); "
                "pathlib.Path('ready').write_text('yes'); deadline=time.monotonic()+5; "
                "exec(\"while not pathlib.Path('release').exists() and time.monotonic()<deadline: time.sleep(.02)\")")
        first = self.start("first", code)
        self.await_path(self.root / "ready", first)
        second = self.start("busy", "raise SystemExit('must not execute')")
        second.communicate(timeout=5)
        self.assertNotEqual(second.returncode, 0)
        self.assertFalse((self.root / "busy").exists())
        first.kill()
        first.communicate(timeout=5)
        self.assertFalse(self.lock_available(), "surviving command lost inherited lock")
        self.assertFalse((self.root / "first/result.json").exists())
        (self.root / "release").touch()
        deadline = time.monotonic() + 5
        while not self.lock_available():
            if time.monotonic() > deadline:
                self.fail("completed command retained the lock")
            time.sleep(0.02)

    def test_shutdown_requests_wait_for_nested_new_session_with_closed_fds(self):
        for signum in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
            with self.subTest(signal=signum):
                label = signal.Signals(signum).name
                ready = self.root / (label + "-ready")
                release = self.root / (label + "-release")
                self.release_files.append(release)
                nested = ("import json,os,pathlib,time; "
                          "fd=int(os.environ['ZISK_SERVER_LOCK_FD']); inherited=True; "
                          "exec(\"try: os.fstat(fd)\\nexcept OSError: inherited=False\"); "
                          f"pathlib.Path({str(ready)!r}).write_text(json.dumps(dict(pid=os.getpid(),sid=os.getsid(0),inherited=inherited))); "
                          "deadline=time.monotonic()+5; "
                          f"exec(\"while not pathlib.Path({str(release)!r}).exists() and time.monotonic()<deadline: time.sleep(.02)\")")
                # Match the actual leaf orchestration: a synchronous manager
                # launches another new session and closes inherited descriptors.
                code = ("import os,subprocess,sys; os.fstat(int(os.environ['ZISK_SERVER_LOCK_FD'])); "
                        f"p=subprocess.Popen([sys.executable,'-c',{nested!r}],start_new_session=True,close_fds=True); "
                        "sys.exit(p.wait())")
                process = self.start(label, code)
                self.await_path(ready, process)
                child = json.loads(ready.read_text())
                self.assertFalse(child["inherited"])
                self.assertEqual(child["pid"], child["sid"])
                process.send_signal(signum)
                self.await_path(self.root / label / "shutdown-request.json", process)
                self.assertIsNone(process.poll(), "shutdown request terminated the recorder")
                self.assertFalse(self.lock_available(), "shutdown request released the lock")
                os.kill(child["pid"], 0)
                self.assertFalse((self.root / label / "result.json").exists())
                release.touch()
                stdout, stderr = process.communicate(timeout=7)
                self.assertEqual(process.returncode, 0, (stdout, stderr))
                self.check_receipt(label, "completed_after_shutdown_request", 0)
                result = json.loads((self.root / label / "result.json").read_text())
                self.assertEqual(result["shutdown_signals_received"], {label: 1})
                self.assertFalse(result["stage_cancelled"])
                self.assertTrue(self.lock_available())


if __name__ == "__main__":
    unittest.main()
