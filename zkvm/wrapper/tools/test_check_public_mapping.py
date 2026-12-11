"""Synthetic current-L2 public ABI fixtures."""

import struct
import unittest

from check_public_mapping import MappingError, check_public_mapping


PRIME = (1 << 64) - (1 << 32) + 1
STATEMENT = bytes(range(209))
KEY = struct.pack("<4Q", 0, 11, 1 << 40, PRIME - 1)
OUTPUTS = tuple(
    first | (first + 1) << 8 | (first + 2) << 16 | (first + 3) << 24
    for first in range(0, 208, 4)
) + (208,) + (0,) * 11
PUBLICS = b"\x01" + b"\0" * 7 + KEY + struct.pack("<64Q", *OUTPUTS)


def replace_word(words, index, value):
    offset = index * 8
    return words[:offset] + struct.pack("<Q", value) + words[offset + 8:]


class PublicMappingTests(unittest.TestCase):
    def test_matches_public_mapping(self):
        self.assertEqual(check_public_mapping(STATEMENT, PUBLICS, KEY), {
            "public_mapping_matches": True,
            "cryptographic_verification": False,
            "statement_bytes": 209,
            "leaf_flag": 1,
            "program_key_words": 4,
            "output_words": 64,
            "public_words": 69,
        })

    def test_requires_leaf_flag(self):
        for flag in (0, 2):
            with self.subTest(flag=flag), self.assertRaisesRegex(MappingError, "flag 1"):
                check_public_mapping(STATEMENT, replace_word(PUBLICS, 0, flag), KEY)

    def test_rejects_noncanonical_words(self):
        for index in (0, 1, 4, 5, 68):
            with self.subTest(index=index), self.assertRaisesRegex(
                MappingError, f"public vector word {index} is outside Goldilocks"
            ):
                check_public_mapping(STATEMENT, replace_word(PUBLICS, index, PRIME), KEY)
        with self.assertRaisesRegex(MappingError, "expected program key word 3"):
            check_public_mapping(STATEMENT, PUBLICS, replace_word(KEY, 3, PRIME))

    def test_checks_each_key_word(self):
        for index, key_word in enumerate(struct.unpack("<4Q", KEY)):
            with self.subTest(index=index), self.assertRaisesRegex(MappingError, "differs"):
                wrong_key = replace_word(KEY, index, key_word - 1 if key_word else 1)
                check_public_mapping(STATEMENT, PUBLICS, wrong_key)

    def test_checks_all_outputs_without_truncating(self):
        for slot, output in enumerate(OUTPUTS):
            with self.subTest(slot=slot), self.assertRaisesRegex(
                MappingError, f"slot {slot} differs"
            ):
                check_public_mapping(
                    STATEMENT, replace_word(PUBLICS, 5 + slot, output + (1 << 32)), KEY
                )

    def test_viewing_key_and_salt_share_a_slot(self):
        # Statement byte 176 ends the 33-byte viewing key. Bytes 177–179
        # start the salt commitment in the same word.
        with self.assertRaisesRegex(MappingError, "slot 44 differs"):
            check_public_mapping(STATEMENT, replace_word(PUBLICS, 5 + 44, 0xB0), KEY)
        with self.assertRaisesRegex(MappingError, "slot 52 differs"):
            check_public_mapping(STATEMENT, replace_word(PUBLICS, 5 + 52, 0x1D0), KEY)

    def test_requires_exact_raw_input_lengths(self):
        good_inputs = (STATEMENT, PUBLICS, KEY)
        for index, good in enumerate(good_inputs):
            for malformed in (good[:-1], good + b"\0"):
                args = list(good_inputs)
                args[index] = malformed
                with self.subTest(index=index, length=len(malformed)), self.assertRaisesRegex(
                    MappingError, "exactly"
                ):
                    check_public_mapping(*args)
        for envelope in (struct.pack("<Q", 69) + PUBLICS, PUBLICS + struct.pack("<Q", 42)):
            with self.assertRaisesRegex(MappingError, "public vector must contain exactly"):
                check_public_mapping(STATEMENT, envelope, KEY)


if __name__ == "__main__":
    unittest.main()
