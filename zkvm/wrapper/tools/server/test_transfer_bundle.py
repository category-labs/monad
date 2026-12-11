"""Small integrity tests; no prover, compiler, or benchmark is launched."""
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest

import transfer_bundle as bundle
from initialize_run import initialize, restore_sources
from collect_results import select_files


class TransferTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name).resolve()

    def tearDown(self):
        self.temp.cleanup()

    def sample(self):
        source = self.root / "input.bin"
        source.write_bytes(bytes(range(256)))
        plan = self.root / "plan.json"
        plan.write_text(json.dumps({"format": "zisk-private-transfer-plan-v1", "files": [
            {"source": str(source), "path": "fixture/input.bin", "bytes": 256,
             "sha256": bundle.sha(source)}]}))
        receipt = bundle.pack(plan, self.root / "packed")
        return receipt

    def test_pack_restore_and_reject_extra_file(self):
        receipt = self.sample()
        result = bundle.unpack(self.root / "packed/transfer.tar", receipt["archive_sha256"],
                               receipt["manifest_sha256"], self.root / "restored")
        self.assertTrue(result["verified"])
        (self.root / "restored/extra").write_bytes(b"x")
        with self.assertRaisesRegex(ValueError, "inventory"):
            bundle.verify(self.root / "restored", receipt["manifest_sha256"])

    def test_trusted_hashes_and_mutated_payload(self):
        receipt = self.sample()
        with self.assertRaisesRegex(ValueError, "archive digest"):
            bundle.unpack(self.root / "packed/transfer.tar", "0" * 64,
                          receipt["manifest_sha256"], self.root / "bad")
        self.assertFalse((self.root / "bad").exists())
        payload = self.root / "packed/payload"
        with self.assertRaisesRegex(ValueError, "manifest digest"):
            bundle.verify(payload, "0" * 64)
        (payload / "fixture/input.bin").write_bytes(b"a" * 256)
        with self.assertRaisesRegex(ValueError, "payload differs"):
            bundle.verify(payload, receipt["manifest_sha256"])

    def test_canonical_paths(self):
        for name in ("../a", "/a", "a/../b", "a//b", "a/./b", "a\\b", "C:/x", "a/", ""):
            with self.subTest(name=name), self.assertRaises(ValueError):
                bundle.canonical(name)

    def test_archive_link_rejected_before_output(self):
        archive = self.root / "link.tar"
        with tarfile.open(archive, "w") as tar:
            info = tarfile.TarInfo("link")
            info.type = tarfile.SYMTYPE
            info.linkname = "../escape"
            info.mode = 0o600
            tar.addfile(info)
        with self.assertRaisesRegex(ValueError, "nonregular"):
            bundle.unpack(archive, bundle.sha(archive), "0" * 64, self.root / "bad")
        self.assertFalse((self.root / "bad").exists())

    def test_output_reuse_rejected(self):
        receipt = self.sample()
        with self.assertRaisesRegex(ValueError, "output exists"):
            bundle.unpack(self.root / "packed/transfer.tar", receipt["archive_sha256"],
                          receipt["manifest_sha256"], self.root / "packed")

    def test_source_archive_restore_checks_manifest(self):
        root = self.root / "sources"
        root.mkdir()
        data = b"source content\n"
        archive = root / "sources.tar.gz"
        with tarfile.open(archive, "w:gz") as tar:
            info = tarfile.TarInfo("monad/test.rs")
            info.size = len(data)
            info.mode = 0o600
            tar.addfile(info, io.BytesIO(data))
        manifest = root / "source-files.json"
        manifest.write_text(json.dumps([{"path": "monad/test.rs", "bytes": len(data),
                            "sha256": bundle.hashlib.sha256(data).hexdigest()}]))
        (root / "source-audit.json").write_text(json.dumps({"archive_sha256": bundle.sha(archive),
                  "source_manifest_sha256": bundle.sha(manifest)}))
        result = restore_sources(root, self.root / "source-out")
        self.assertEqual(result["files"], 1)
        self.assertEqual((self.root / "source-out/monad/test.rs").read_bytes(), data)
        manifest.write_text("[]")
        with self.assertRaisesRegex(ValueError, "manifest changed"):
            restore_sources(root, self.root / "wrong-source")

    def test_initializer_refuses_package_overlap_before_writing(self):
        receipt = self.sample()
        package = self.root / "packed/payload"
        with self.assertRaisesRegex(ValueError, "overlap"):
            initialize(package, receipt["manifest_sha256"], package / "new-run")
        self.assertFalse((package / "new-run").exists())
        bundle.verify(package, receipt["manifest_sha256"])

    def test_result_selection_records_regeneration_exclusions(self):
        run = self.root / "run"
        setup = run / "artifacts/phase1/poseidon2-setup/provingKey"
        setup.mkdir(parents=True)
        (run / "INITIALIZATION.json").write_text("{}")
        (setup / "a.consttree").write_bytes(b"tree")
        (setup / "a.verkey.json").write_text("{}")
        files, excluded = select_files(run)
        self.assertEqual(len(files), 2)
        self.assertEqual(excluded[0]["path"], "artifacts/phase1/poseidon2-setup/provingKey/a.consttree")
        all_files, excluded = select_files(run, full_setup=True)
        self.assertEqual(len(all_files), 3)
        self.assertFalse(excluded)


if __name__ == "__main__":
    unittest.main()
