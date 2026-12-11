// Public synthetic fixture constants. This helper never accepts deployment keys.
#include <category/core/poseidon2.hpp>

#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>

#include <array>
#include <cstdio>
#include <cstring>

int main()
{
    // Pinned zkvm/test/corpus/test_corpus_builder.cpp public test seeds.
    std::array<unsigned char, 32> secret{};
    secret[28] = 0xca;
    secret[29] = 0xfe;
    secret[30] = 0xf0;
    secret[31] = 0x0d;
    std::array<unsigned char, 32> salt{};
    salt[28] = 0x5a;
    salt[29] = 0x17;
    salt[30] = 0x00;
    salt[31] = 0xd5;
    auto *const context = BN_CTX_new();
    auto *const group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    auto *const scalar = BN_bin2bn(secret.data(), secret.size(), nullptr);
    auto *const point = group ? EC_POINT_new(group) : nullptr;
    std::array<unsigned char, 33> key{};
    bool const okay = context && group && scalar && point &&
        EC_POINT_mul(group, point, scalar, nullptr, nullptr, context) == 1 &&
        EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED,
            key.data(), key.size(), context) == key.size();
    EC_POINT_free(point);
    BN_free(scalar);
    EC_GROUP_free(group);
    BN_CTX_free(context);
    if (!okay || !monad::poseidon2_test_vectors()) {
        std::fputs("fixture key/Poseidon2 helper failed\n", stderr);
        return 1;
    }
    constexpr char label[] = "monad-l2/salt-commitment/v1";
    std::array<unsigned char, sizeof(label) - 1 + 32> preimage{};
    std::memcpy(preimage.data(), label, sizeof(label) - 1);
    std::memcpy(preimage.data() + sizeof(label) - 1, salt.data(), salt.size());
    std::array<unsigned char, 32> commitment{};
    monad_poseidon2_256(preimage.data(), preimage.size(), commitment.data());
    std::printf("{\n  \"operator_pk_x\": \"0x");
    for (std::size_t i = 1; i < key.size(); ++i) std::printf("%02x", key[i]);
    std::printf("\",\n  \"operator_pk_odd\": %u,\n  \"salt_commitment\": \"0x", key[0] == 3 ? 1u : 0u);
    for (unsigned char const byte : commitment) std::printf("%02x", byte);
    std::puts("\"\n}");
}
