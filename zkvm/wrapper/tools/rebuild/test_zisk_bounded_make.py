"""Small Linux-only tests; no compiler, build, or proof is invoked."""
import importlib.util
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch


@unittest.skipUnless(os.name == 'posix', 'the make shim requires Linux fcntl')
class RealMakePathTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.wrapper = Path(__file__).with_name('zisk_bounded_make.py').resolve()
        spec = importlib.util.spec_from_file_location('bounded_make_tested', self.wrapper)
        self.module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.module)
        self.executable = self.root / 'real-make'
        self.executable.write_text('#!/bin/sh\nexit 0\n')
        self.executable.chmod(0o700)

    def choose(self, path):
        with patch.dict(os.environ, {'ZISK_REAL_MAKE': str(path)}):
            return self.module.real_make_path(self.wrapper)

    def test_explicit_absolute_executable(self):
        self.assertEqual(self.choose(self.executable), str(self.executable.resolve()))

    def test_symbolic_link_to_real_executable(self):
        alias = self.root / 'alias'
        alias.symlink_to(self.executable)
        self.assertEqual(self.choose(alias), str(self.executable.resolve()))

    def test_default_path_is_unchanged(self):
        with patch.dict(os.environ, {}, clear=True):
            if Path('/usr/bin/make').is_file():
                self.assertEqual(self.module.real_make_path(self.wrapper),
                                 str(Path('/usr/bin/make').resolve()))
            else:
                with self.assertRaises(FileNotFoundError):
                    self.module.real_make_path(self.wrapper)

    def test_reject_invalid_paths(self):
        nonexecutable = self.root / 'not-executable'
        nonexecutable.write_text('data')
        nonexecutable.chmod(0o600)
        for path in ['', 'relative/make', self.root, nonexecutable, self.root / 'missing']:
            with self.subTest(path=str(path)), self.assertRaises((ValueError, FileNotFoundError)):
                self.choose(path)

    def test_reject_self_aliases_and_installed_copy(self):
        symbolic = self.root / 'symbolic'
        symbolic.symlink_to(self.wrapper)
        copied = self.root / 'copied'
        shutil.copyfile(self.wrapper, copied)
        copied.chmod(0o700)
        # A hard link may cross devices when the source is on DrvFS. Use the
        # private copy as the wrapper for this independent inode-alias check.
        hardlink = self.root / 'hardlink'
        os.link(copied, hardlink)
        for path in [self.wrapper, symbolic, copied]:
            with self.subTest(path=str(path)), self.assertRaises(ValueError):
                self.choose(path)
        with patch.dict(os.environ, {'ZISK_REAL_MAKE': str(hardlink)}):
            with self.assertRaises(ValueError):
                self.module.real_make_path(copied)


if __name__ == '__main__':
    unittest.main()
