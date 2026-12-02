// Copyright (C) 2025-26 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

#include <category/execution/domain/hpke.hpp>

#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>

#include <gtest/gtest.h>

#include <malloc.h>
#include <stdlib.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

using namespace monad;
using namespace monad::domain;

namespace
{
    // How many more AWS-LC allocations succeed.
    size_t allocations_left = static_cast<size_t>(-1);

    bool take_allocation()
    {
        if (allocations_left == 0) {
            return false;
        }
        --allocations_left;
        return true;
    }
}

// AWS-LC allocates through these functions when the program defines them.
extern "C"
{
void *OPENSSL_memory_alloc(size_t const size)
{
    return take_allocation() ? ::malloc(size) : nullptr;
}

void *OPENSSL_memory_realloc(void *const ptr, size_t const size)
{
    return take_allocation() ? ::realloc(ptr, size) : nullptr;
}

void OPENSSL_memory_free(void *const ptr)
{
    ::free(ptr);
}

size_t OPENSSL_memory_get_size(void *const ptr)
{
    return ::malloc_usable_size(ptr);
}
}

namespace
{
    constexpr uint64_t DOMAIN_A = 0x510000004eaf;
    constexpr uint64_t DOMAIN_B = 0x520000004eaf;

    constexpr std::string_view X25519_PRIVATE_KEY_1 =
        R"(-----BEGIN PRIVATE KEY-----
MC4CAQAwBQYDK2VuBCIEIBERERERERERERERERERERERERERERERERERERERERER
-----END PRIVATE KEY-----
)";
    constexpr std::string_view X25519_PRIVATE_KEY_2 =
        R"(-----BEGIN PRIVATE KEY-----
MC4CAQAwBQYDK2VuBCIEICIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIi
-----END PRIVATE KEY-----
)";
    constexpr std::string_view X25519_PUBLIC_KEY =
        R"(-----BEGIN PUBLIC KEY-----
MCowBQYDK2VuAyEAe06Qm75//kTEZaIgA31gjuNYl9Me+XLwf3SJLLD3PxM=
-----END PUBLIC KEY-----
)";
    constexpr std::string_view X25519_ENCRYPTED_PRIVATE_KEY =
        R"(-----BEGIN ENCRYPTED PRIVATE KEY-----
MIGjMF8GCSqGSIb3DQEFDTBSMDEGCSqGSIb3DQEFDDAkBBDb4fE0DEUGmlZtdTIe
Gn3bAgIIADAMBggqhkiG9w0CCQUAMB0GCWCGSAFlAwQBKgQQhawEy6jZ/nwwcah6
QUsf+ARAG+PYDVv2hok3nizXq3yxknY4NN6n5aaTMmJ+PZgwhK2hI0PNpONUU+ks
XThzuqMyRL7NY9sNikRrjCx1huYNjw==
-----END ENCRYPTED PRIVATE KEY-----
)";
    // X25519_PRIVATE_KEY_1, encrypted with an empty password.
    constexpr std::string_view X25519_EMPTY_PASSWORD_PRIVATE_KEY =
        R"(-----BEGIN ENCRYPTED PRIVATE KEY-----
MIGjMF8GCSqGSIb3DQEFDTBSMDEGCSqGSIb3DQEFDDAkBBDUk+N+iWi0oBq5vgl3
e13iAgIIADAMBggqhkiG9w0CCQUAMB0GCWCGSAFlAwQBKgQQbGgUoHEQ7Yx7FI0M
CbOkzQRAQr46VfMcnNKVL4ktFnAAtjkWPkMaSsK5R+L6AxgEYgsfRbOLxmPY3XKy
RcfDqtRrupsMHJWjwWSvT7z6l87fgw==
-----END ENCRYPTED PRIVATE KEY-----
)";
    constexpr std::string_view P256_PRIVATE_KEY =
        R"(-----BEGIN PRIVATE KEY-----
MIGHAgEAMBMGByqGSM49AgEGCCqGSM49AwEHBG0wawIBAQQgAAAAAAAAAAAAAAAA
AAAAAAAAAAAAAAAAAAAAAAAAAAGhRANCAARrF9Hy4SxCR/i85uVjpEDydwN9gS3r
M6D0oTlF2JjClk/jQuL+Gn+bjufrSnwPnhYrzjNXazFezsu2QGg3v1H1
-----END PRIVATE KEY-----
)";
    constexpr std::string_view SECP256K1_PRIVATE_KEY =
        R"(-----BEGIN PRIVATE KEY-----
MIGEAgEAMBAGByqGSM49AgEGBSuBBAAKBG0wawIBAQQgAAAAAAAAAAAAAAAAAAAA
AAAAAAAAAAAAAAAAAAAAAAGhRANCAAR5vmZ++dy7rFWgYpXOhwsHApv82y3OKNlZ
8oFbFvgXmEg62ncmo8RlXaT7/A4RCKj9F7RIpoVUGZxH0I/7ENS4
-----END PRIVATE KEY-----
)";

    // The seed 0x11 * 32. Its raw private key is 32 bytes, like an X25519 key.
    constexpr std::string_view ED25519_PRIVATE_KEY =
        R"(-----BEGIN PRIVATE KEY-----
MC4CAQAwBQYDK2VwBCIEIBERERERERERERERERERERERERERERERERERERERERER
-----END PRIVATE KEY-----
)";

    class TempDirectory
    {
        std::filesystem::path path_;

    public:
        TempDirectory()
        {
            std::array<char, 64> pattern{};
            std::ranges::copy(
                std::string_view{"/tmp/monad-hpke-test-XXXXXX"},
                pattern.begin());
            if (char *const result = ::mkdtemp(pattern.data())) {
                path_ = result;
            }
        }

        ~TempDirectory()
        {
            std::error_code error;
            std::filesystem::remove_all(path_, error);
        }

        [[nodiscard]] std::filesystem::path write(
            std::string_view const name, std::string_view const contents) const
        {
            auto const path = path_ / name;
            std::ofstream stream{path, std::ios::binary};
            stream << contents;
            EXPECT_TRUE(stream.good());
            return path;
        }
    };

    // Throws if the key does not load.
    PrivateDomainKey load_key(
        TempDirectory const &directory,
        std::string_view const key = X25519_PRIVATE_KEY_1)
    {
        return PrivateDomainKey::load(directory.write("domain.pem", key))
            .value();
    }

    byte_string independent_payload()
    {
        // pyhpke 0.6.5, X25519_PRIVATE_KEY_1 (0x11 * 32), ephemeral key
        // derived from ikm 0x33 * 32, empty info, the transaction ad of
        // DOMAIN_A, plaintext 0x01 || 02 c0.
        return *from_hex(
            "a04588b74683334f6e7670db45cca1288fc2c1499d78715d9456f5d99261a823"
            "a3c6898d05630de04949dbf70f2e544a52814e");
    }

    byte_string recipient_public_key()
    {
        // Public key for the raw X25519 private key 0x22 * 32.
        return *from_hex(
            "0faa684ed28867b97f4a6a2dee5df8ce974e76b7018e3f22a1c4cf2678570f20");
    }

    byte_string unsupported_frame_payload()
    {
        // As independent_payload(), with plaintext 0x02 || 02 c0.
        return *from_hex(
            "a04588b74683334f6e7670db45cca1288fc2c1499d78715d9456f5d99261a823"
            "a0c689a82ea48f73b08a599ad8a0dedff0199c");
    }

    byte_string zero_shared_secret_payload()
    {
        // As independent_payload(), but enc is the all-zero point and the
        // ciphertext is sealed under the key schedule of an all-zero shared
        // secret, so it opens unless that shared secret is rejected.
        return *from_hex(
            "0000000000000000000000000000000000000000000000000000000000000000"
            "c809eff9d7fc63ad1ff78be2f27be8f1747f61");
    }
}

// RFC 9180 Appendix A.1.1: DHKEM(X25519, HKDF-SHA256), HKDF-SHA256,
// AES-128-GCM, Base mode, sequence number 0.
TEST(PrivateDomainHpke, opens_rfc9180_base_vector)
{
    byte_string const sk_r = *from_hex(
        "4612c550263fc8ad58375df3f557aac531d26850903e55a9f23f21d8534e8ac8");
    byte_string const enc = *from_hex(
        "37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431");
    byte_string const info =
        *from_hex("4f6465206f6e2061204772656369616e2055726e");
    byte_string const aad = *from_hex("436f756e742d30");
    byte_string const ct = *from_hex(
        "f938558b5d72f1a23810b4be2ab4f84331acc02fc97babc53a52ae8218a355a9"
        "6d8770ac83d07bea87e13c512a");
    byte_string const pt =
        *from_hex("4265617574792069732074727574682c20747275746820626561757479");

    auto result = detail::hpke_base_open_x25519(sk_r, enc, info, aad, ct);

    ASSERT_TRUE(result.has_value()) << result.assume_error().message().c_str();
    EXPECT_EQ(result.value(), pt);

    auto const wrong_aad =
        detail::hpke_base_open_x25519(sk_r, enc, info, {}, ct);
    ASSERT_TRUE(wrong_aad.has_error());
    EXPECT_EQ(
        wrong_aad.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
}

TEST(PrivateDomainHpke, encodes_transaction_ad)
{
    EXPECT_EQ(
        private_domain_transaction_ad(DOMAIN_A),
        *from_hex(
            "0000000000000000000000000000000000000000000000000000000000000040"
            "0000000000000000000000000000000000000000000000000000510000004eaf"
            "000000000000000000000000000000000000000000000000000000000000001f"
            "6d6f6e61642d7472616e73616374696f6e2d656e6372797074696f6e2d76310"
            "0"));
}

TEST(PrivateDomainHpke, opens_independent_transaction_vector)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    auto result = key.open_transaction(DOMAIN_A, independent_payload());

    ASSERT_TRUE(result.has_value());
    EXPECT_EQ(result.value(), (byte_string{0x02, 0xc0}));
}

TEST(PrivateDomainHpke, open_preserves_independent_plaintexts)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const ad = private_domain_transaction_ad(DOMAIN_A);

    for (auto const &[payload, plaintext] :
         {std::pair{independent_payload(), byte_string{0x01, 0x02, 0xc0}},
          std::pair{
              unsupported_frame_payload(), byte_string{0x02, 0x02, 0xc0}}}) {
        auto const result = key.open(payload, ad);

        ASSERT_TRUE(result.has_value());
        EXPECT_EQ(result.value(), plaintext);
    }
}

TEST(PrivateDomainHpke, open_binds_associated_data)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const payload = independent_payload();

    for (auto const &ad :
         {byte_string{}, private_domain_transaction_ad(DOMAIN_B)}) {
        auto const result = key.open(payload, ad);

        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
    }
}

TEST(PrivateDomainHpke, open_rejects_truncated_payloads)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const payload = independent_payload();
    auto const ad = private_domain_transaction_ad(DOMAIN_A);

    for (size_t size = 0; size < payload.size(); ++size) {
        SCOPED_TRACE(size);
        auto const result =
            key.open(byte_string_view{payload}.substr(0, size), ad);

        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
    }
}

TEST(PrivateDomainHpke, open_rejects_tampering_and_the_wrong_key)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const payload = independent_payload();
    auto const ad = private_domain_transaction_ad(DOMAIN_A);

    for (size_t const offset : {0uz, 32uz, payload.size() - 1}) {
        SCOPED_TRACE(offset);
        auto tampered = payload;
        tampered[offset] ^= 1;
        auto const result = key.open(tampered, ad);

        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
    }

    TempDirectory const wrong_key_directory;
    auto const wrong_key = load_key(wrong_key_directory, X25519_PRIVATE_KEY_2);
    auto const result = wrong_key.open(payload, ad);
    ASSERT_TRUE(result.has_error());
    EXPECT_EQ(result.assume_error(), PrivateDomainHpkeError::DecryptionFailed);

    // A rejection must not leave an error that affects the next call.
    EXPECT_TRUE(key.open(payload, ad).has_value());
}

TEST(PrivateDomainHpke, open_accepts_empty_plaintext_without_transaction_frame)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    TempDirectory const recipient_directory;
    auto const recipient = load_key(recipient_directory, X25519_PRIVATE_KEY_2);
    auto const ad = private_domain_transaction_ad(DOMAIN_A);
    auto const sealed = key.seal({}, recipient_public_key(), ad, {});

    ASSERT_TRUE(sealed.has_value());
    EXPECT_EQ(sealed.value().size(), 32 + 16);
    auto const opened = recipient.open(sealed.value(), ad);
    ASSERT_TRUE(opened.has_value());
    EXPECT_TRUE(opened.value().empty());

    auto const transaction =
        recipient.open_transaction(DOMAIN_A, sealed.value());
    ASSERT_TRUE(transaction.has_error());
    EXPECT_EQ(
        transaction.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
}

TEST(PrivateDomainHpke, rejects_tampering_and_the_wrong_key)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto tampered = independent_payload();
    tampered.back() ^= 1;

    EXPECT_EQ(
        key.open_transaction(DOMAIN_A, tampered).assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);

    TempDirectory const wrong_key_directory;
    auto const wrong_key = load_key(wrong_key_directory, X25519_PRIVATE_KEY_2);
    EXPECT_EQ(
        wrong_key.open_transaction(DOMAIN_A, independent_payload())
            .assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);
}

// The payload authenticates, but its frame byte is not 0x01.
TEST(PrivateDomainHpke, rejects_an_unsupported_frame)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    EXPECT_EQ(
        key.open_transaction(DOMAIN_A, unsupported_frame_payload())
            .assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);
}

// Running out of memory says nothing about the payload, so it must not be
// reported as a transaction that does not open.
TEST(PrivateDomainHpkeDeathTest, aborts_on_an_allocation_failure)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const payload = independent_payload();

    // Fail the HPKE context's allocation, then the first one after it.
    EXPECT_DEATH(
        {
            allocations_left = 0;
            (void)key.open_transaction(DOMAIN_A, payload);
        },
        "failed to allocate an HPKE context");
    EXPECT_DEATH(
        {
            allocations_left = 1;
            (void)key.open_transaction(DOMAIN_A, payload);
        },
        "allocation failed while opening a private domain payload");
}

// The associated data names the domain, so a transaction sealed for one
// domain does not open in another, even under the same key.
TEST(PrivateDomainHpke, binds_transactions_to_their_domain)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    EXPECT_TRUE(
        key.open_transaction(DOMAIN_A, independent_payload()).has_value());
    EXPECT_EQ(
        key.open_transaction(DOMAIN_B, independent_payload()).assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);
}

TEST(PrivateDomainHpke, rejects_structurally_invalid_payloads)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    // Shorter than enc, a frame byte and a tag; then all-zero.
    for (byte_string const &payload :
         {byte_string{}, byte_string(48, 0), byte_string(49, 0)}) {
        auto const result = key.open_transaction(DOMAIN_A, payload);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::DecryptionFailed);
    }
}

// RFC 9180 section 7.1.4: a low-order enc yields an all-zero shared secret,
// which must be rejected. The payload is otherwise valid for this key.
TEST(PrivateDomainHpke, rejects_an_all_zero_shared_secret)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    EXPECT_EQ(
        key.open_transaction(DOMAIN_A, zero_shared_secret_payload())
            .assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);
}

TEST(PrivateDomainHpke, rejects_unloadable_keys)
{
    TempDirectory const directory;
    auto const present = directory.write("present.pem", X25519_PRIVATE_KEY_1);
    std::vector<std::filesystem::path> const paths{
        directory.write("public.pem", X25519_PUBLIC_KEY),
        directory.write("encrypted.pem", X25519_ENCRYPTED_PRIVATE_KEY),
        directory.write(
            "empty_password.pem", X25519_EMPTY_PASSWORD_PRIVATE_KEY),
        directory.write("malformed.pem", "not a private key"),
        present.string() + ".missing"};

    for (auto const &path : paths) {
        auto const result = PrivateDomainKey::load(path);
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(result.assume_error(), PrivateDomainHpkeError::KeyLoadFailed);
    }
}

TEST(PrivateDomainHpke, rejects_non_x25519_private_keys)
{
    TempDirectory const directory;
    for (auto const &[name, key] :
         {std::pair{"p256.pem", P256_PRIVATE_KEY},
          std::pair{"secp256k1.pem", SECP256K1_PRIVATE_KEY},
          std::pair{"ed25519.pem", ED25519_PRIVATE_KEY}}) {
        auto const result = PrivateDomainKey::load(directory.write(name, key));

        ASSERT_TRUE(result.has_error()) << name;
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::InvalidPrivateKey)
            << name;
    }
}

TEST(PrivateDomainHpke, salt_prf_matches_independent_vectors)
{
    TempDirectory const directory;
    auto const key = load_key(directory);

    struct TestCase
    {
        byte_string input;
        char const *expected;
    };

    // Python hashlib/hmac: HKDF-Extract of raw 0x11 * 32 with zero salt, then
    // HKDF-Expand with abi.encode("monad-precompile-salt-key-v1") and HMAC of
    // each test input.
    for (auto const &test_case : {
             TestCase{
                 {},
                 "48fd0dff89e17a4667abccfa028f430b"
                 "914a46acadc8391c8d3ededb43d8da53"},
             TestCase{
                 {0xa1, 0xb2, 0xc3},
                 "8f4a505f488609c9d915a08512e6bc22"
                 "eb7ebf0b4382d6188cc002171b3fa62b"},
         }) {
        SCOPED_TRACE(test_case.input.size());
        bytes32_t output{};
        auto const result = key.salt_prf(test_case.input, output);
        ASSERT_TRUE(result.has_value());
        EXPECT_EQ(
            (byte_string_view{output.bytes, sizeof(output.bytes)}),
            from_hex(test_case.expected).value());
    }
}

TEST(PrivateDomainHpke, salt_prf_depends_on_source_key)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const other_key = load_key(directory, X25519_PRIVATE_KEY_2);
    byte_string const input{0xa1, 0xb2, 0xc3};
    bytes32_t first{};
    bytes32_t second{};
    ASSERT_TRUE(key.salt_prf(input, first).has_value());
    ASSERT_TRUE(other_key.salt_prf(input, second).has_value());
    EXPECT_NE(first, second);
}

TEST(PrivateDomainHpke, seal_matches_independent_vector)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    byte_string const plaintext{0xde, 0xad, 0xbe, 0xef};
    byte_string const ad{0x01, 0x02};
    byte_string const randomness_input{0xa1, 0xb2, 0xc3};

    auto const result =
        key.seal(plaintext, recipient_public_key(), ad, randomness_input);

    ASSERT_TRUE(result.has_value());
    // Independently computed with Python cryptography 50.0.2 and the RFC
    // 9180 labeled HKDF operations. The persistent seed uses raw 0x11 * 32,
    // zero salt and abi.encode("monad-seed-key-v1"). HMAC-SHA256 of the
    // opaque test input above supplies the ephemeral X25519 private bytes.
    EXPECT_EQ(
        result.value(),
        *from_hex(
            "f84288f61b65f5f7216d41589383ede4469528436f9525c3de5d04b707019420"
            "493bdd5001ee1a90409a220aecc2c023e10ec51b"));
}

TEST(PrivateDomainHpke, sealing_authenticates_associated_data)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    TempDirectory const recipient_directory;
    auto const recipient = load_key(recipient_directory, X25519_PRIVATE_KEY_2);
    byte_string const plaintext{0xde, 0xad, 0xbe, 0xef};
    byte_string const ad{0x01, 0x02};
    byte_string const randomness_input{0xa1, 0xb2, 0xc3};
    auto const result =
        key.seal(plaintext, recipient_public_key(), ad, randomness_input);

    ASSERT_TRUE(result.has_value());
    byte_string_view const payload = result.value();
    auto const opened = recipient.open(payload, ad);
    ASSERT_TRUE(opened.has_value());
    EXPECT_EQ(opened.value(), plaintext);
    EXPECT_EQ(
        recipient.open(payload, {}).assume_error(),
        PrivateDomainHpkeError::DecryptionFailed);
}

TEST(PrivateDomainHpke, reproduces_sealing_and_salt_after_key_reload)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const reloaded = load_key(directory);
    byte_string const plaintext{0x01, 0x02};
    byte_string const randomness_input{0xa1, 0xb2, 0xc3};
    auto const expected =
        key.seal(plaintext, recipient_public_key(), {}, randomness_input);

    ASSERT_TRUE(expected.has_value());
    bytes32_t expected_salt{};
    ASSERT_TRUE(key.salt_prf(randomness_input, expected_salt).has_value());
    for (auto const *const replica : {&key, &reloaded}) {
        auto const result = replica->seal(
            plaintext, recipient_public_key(), {}, randomness_input);
        ASSERT_TRUE(result.has_value());
        EXPECT_EQ(result.value(), expected.value());
        bytes32_t salt{};
        ASSERT_TRUE(replica->salt_prf(randomness_input, salt).has_value());
        EXPECT_EQ(salt, expected_salt);
    }
}

TEST(PrivateDomainHpke, preserves_sealing_and_salt_after_key_move)
{
    TempDirectory const directory;
    auto key = load_key(directory);
    byte_string const plaintext{0x01, 0x02};
    byte_string const randomness_input{0xa1, 0xb2, 0xc3};
    auto const expected =
        key.seal(plaintext, recipient_public_key(), {}, randomness_input);
    ASSERT_TRUE(expected.has_value());
    bytes32_t expected_salt{};
    ASSERT_TRUE(key.salt_prf(randomness_input, expected_salt).has_value());

    auto moved = std::move(key);
    auto const after_construction =
        moved.seal(plaintext, recipient_public_key(), {}, randomness_input);
    ASSERT_TRUE(after_construction.has_value());
    EXPECT_EQ(after_construction.value(), expected.value());
    bytes32_t salt{};
    ASSERT_TRUE(moved.salt_prf(randomness_input, salt).has_value());
    EXPECT_EQ(salt, expected_salt);

    TempDirectory const other_directory;
    auto assigned = load_key(other_directory, X25519_PRIVATE_KEY_2);
    assigned = std::move(moved);
    auto const after_assignment =
        assigned.seal(plaintext, recipient_public_key(), {}, randomness_input);
    ASSERT_TRUE(after_assignment.has_value());
    EXPECT_EQ(after_assignment.value(), expected.value());
    ASSERT_TRUE(assigned.salt_prf(randomness_input, salt).has_value());
    EXPECT_EQ(salt, expected_salt);
}

TEST(PrivateDomainHpke, sealing_randomness_depends_on_source_key_and_input)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    TempDirectory const other_directory;
    auto const other_key = load_key(other_directory, X25519_PRIVATE_KEY_2);
    byte_string const plaintext{0x01, 0x02};
    byte_string const randomness_input{0xa1, 0xb2, 0xc3};
    auto const original =
        key.seal(plaintext, recipient_public_key(), {}, randomness_input);
    auto const changed_key =
        other_key.seal(plaintext, recipient_public_key(), {}, randomness_input);
    auto const changed_input = key.seal(
        plaintext, recipient_public_key(), {}, byte_string{0xa1, 0xb2, 0xc4});

    ASSERT_TRUE(original.has_value());
    ASSERT_TRUE(changed_key.has_value());
    ASSERT_TRUE(changed_input.has_value());
    EXPECT_NE(
        original.value().substr(0, 32), changed_key.value().substr(0, 32));
    EXPECT_NE(
        original.value().substr(0, 32), changed_input.value().substr(0, 32));
}

TEST(PrivateDomainHpke, seals_empty_plaintext)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    TempDirectory const recipient_directory;
    auto const recipient = load_key(recipient_directory, X25519_PRIVATE_KEY_2);
    auto const sealed = key.seal({}, recipient_public_key(), {}, {});

    ASSERT_TRUE(sealed.has_value());
    EXPECT_EQ(sealed.value().size(), 32 + 16);
    byte_string_view const payload = sealed.value();
    auto const opened = recipient.open(payload, {});
    ASSERT_TRUE(opened.has_value());
    EXPECT_TRUE(opened.value().empty());
}

TEST(PrivateDomainHpke, sealing_rejects_invalid_recipient_keys)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    for (byte_string const &pubkey :
         {byte_string{},
          byte_string(31, 0x22),
          byte_string(33, 0x22),
          byte_string(32, 0)}) {
        auto const result = key.seal({}, pubkey, {}, {});
        ASSERT_TRUE(result.has_error());
        EXPECT_EQ(
            result.assume_error(), PrivateDomainHpkeError::EncryptionFailed);
    }

    // A rejection must not leave an error that affects the next call.
    EXPECT_TRUE(key.seal({}, recipient_public_key(), {}, {}).has_value());
}

TEST(PrivateDomainHpkeDeathTest, sealing_aborts_on_an_allocation_failure)
{
    TempDirectory const directory;
    auto const key = load_key(directory);
    auto const pubkey = recipient_public_key();

    EXPECT_DEATH(
        {
            allocations_left = 0;
            (void)key.seal({}, pubkey, {}, {});
        },
        "allocation failed while sealing a private domain payload");
}
