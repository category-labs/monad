// Copyright (C) 2025 Category Labs, Inc.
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

#include <category/core/address.hpp>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/hex.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/create_contract_address.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_message.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/state_host.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/tx_context.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/vm/code.hpp>
#include <category/vm/evm/access_status.hpp>
#include <category/vm/evm/call_status.hpp>
#include <category/vm/evm/message.hpp>
#include <category/vm/evm/monad/revision.h>
#include <category/vm/evm/opcodes.hpp>
#include <category/vm/evm/result.hpp>
#include <category/vm/evm/revision.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/utils/evm-as/builder.hpp>
#include <category/vm/utils/evm-as/compiler.hpp>
#include <category/vm/utils/evm-as/validator.hpp>
#include <category/vm/vm.hpp>
#include <test/vm/utils/mocked_host.hpp>
#include <test/vm/utils/test_message.hpp>

#include <monad/test/traits_test.hpp>
#include <test_resource_data.h>

#include <ankerl/unordered_dense.h>

#include <nlohmann/json.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::test;

using db_t = TrieDb;

#define PUSH3(x) 0x62, (((x) >> 16) & 0xFF), (((x) >> 8) & 0xFF), ((x) & 0xFF)

namespace
{
    // Model an unresolved callee: access_account can warm it, but its code
    // must not be read on an early CALL failure.
    struct UnresolvedCallHost : vm::test::MockedHost
    {
        mutable size_t code_reads{};

        size_t copy_code(
            Address const &, size_t, uint8_t *, size_t) const noexcept override
        {
            ++code_reads;
            return 0;
        }
    };

    template <Traits traits>
    void init_rb_for_test(
        State &state, StateHost<traits> &host, Address const &sender)
    {
        if constexpr (is_monad_trait_v<traits>) {
            init_reserve_balance_context<traits>(
                state,
                sender,
                host.tx_,
                host.base_fee_per_gas_,
                host.i_,
                host.state_tracer_,
                host.chain_ctx_);
        }
    }
}

TYPED_TEST(TraitsTest, create_with_insufficient)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.balance = 10'000'000'000}}}}}),
        Code{},
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message m{
        .kind = vm::CallKind::Create,
        .gas = 20'000,
        .sender = from,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };
    uint256_t const v{70'000'000'000'000'000}; // too much
    m.value = store_be_as<bytes32_t>(v);

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});
    auto const result =
        execute_create_message<typename TestFixture::Trait>(&h, s, m);

    EXPECT_EQ(result.status_code, CallStatus::InsufficientBalance);
}

// Test that CREATE transactions that fail due to insufficient balance
// do not bump nonce prior to MONAD_FIVE but do bump it after
TYPED_TEST(TraitsTest, create_insufficient_balance_nonce_bump)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0xf8636377b7a998b51a3cf2bd711b870b3ab0ad56_address};
    static constexpr uint64_t initial_nonce = 5;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .nonce = initial_nonce}}}}}),
        Code{},
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message m{
        .kind = vm::CallKind::Create,
        .depth = 0, // top-level transaction
        .gas = 20'000,
        .sender = from,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };
    uint256_t const v{70'000'000'000'000'000}; // too much balance required
    m.value = store_be_as<bytes32_t>(v);

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});

    auto const result =
        execute_create_message<typename TestFixture::Trait>(&h, s, m);

    EXPECT_EQ(result.status_code, CallStatus::InsufficientBalance);

    auto const final_nonce = s.get_nonce(from);
    if constexpr (is_monad_trait_v<typename TestFixture::Trait>) {
        if constexpr (TestFixture::Trait::bumps_nonce_on_unfunded_create()) {
            EXPECT_EQ(final_nonce, initial_nonce + 1);
        }
        else {
            EXPECT_EQ(final_nonce, initial_nonce);
        }
    }
    else {
        // Asserting expected behavior here but noting that this test is
        // unrealistic for ethereum since the sender balance is always
        // sufficient to pay for the gas + value
        EXPECT_EQ(final_nonce, initial_nonce);
    }
}

TYPED_TEST(TraitsTest, create_revert_preserves_access_list_trace)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Berlin);

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from =
        0x5353535353535353535353535353535353535353_address;
    static constexpr uint64_t nonce = 7;

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 10'000'000'000, .nonce = nonce}}}}}),
        Code{},
        BlockHeader{});

    static constexpr auto storage_key =
        0x0000000000000000000000000000000000000000000000000000000000000001_bytes32;

    // PUSH1 0x01; SLOAD; PUSH1 0x00; PUSH1 0x00; REVERT.
    // The CREATE frame touches storage, then fails and is rolled back.
    using monad::literals::operator""_bytes;
    auto const initcode = 0x60015460006000fd_bytes;

    nlohmann::json trace_storage;
    auto const authorities = std::vector<std::optional<Address>>{};
    trace::StateTracer state_tracer = trace::AccessListTracer{
        trace_storage, from, Address{}, std::nullopt, authorities};

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, from);

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Create,
        .depth = 1,
        .gas = 1'000'000,
        .sender = from,
        .input_data = initcode.data(),
        .input_size = initcode.size(),
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };

    auto const contract_address = create_contract_address(from, nonce);
    auto const result =
        execute_create_message<typename TestFixture::Trait>(&h, s, m);
    ASSERT_EQ(result.status_code, CallStatus::Revert);
    EXPECT_FALSE(s.account_exists(contract_address));

    trace::run_tracer<typename TestFixture::Trait>(state_tracer, s);

    auto const expected = nlohmann::json::array({nlohmann::json::object({
        {"address", std::string{"0x"} + to_hex(contract_address)},
        {"storageKeys",
         nlohmann::json::array({std::string{"0x"} + to_hex(storage_key)})},
    })});

    EXPECT_EQ(trace_storage, expected);
}

TYPED_TEST(TraitsTest, eip684_existing_code)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0x36928500bc1dcd7af6a2b4008875cc336b927d57_address};
    static constexpr auto to{
        0xd0e9eb6589febcdb3e681ba6954e881e73b3eef4_address};
    static constexpr auto code_hash{
        0x6b8cebdc2590b486457bbb286e96011bdd50ccc1d8580c1ffb3c89e828462283_bytes32};

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{.balance = 10'000'000'000, .nonce = 7}}}},
             {to,
              StateDelta{
                  .account =
                      {std::nullopt, Account{.code_hash = code_hash}}}}}),
        Code{},
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message m{
        .kind = vm::CallKind::Create,
        .gas = 20'000,
        .sender = from,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };
    uint256_t const v{70'000'000};
    m.value = store_be_as<bytes32_t>(v);

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});
    auto const result =
        execute_create_message<typename TestFixture::Trait>(&h, s, m);
    EXPECT_EQ(result.status_code, CallStatus::InvalidInstruction);
}

TYPED_TEST(TraitsTest, create_nonce_out_of_range)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0x5353535353535353535353535353535353535353_address};
    static constexpr auto new_addr{
        0x58f3f9ebd5dbdf751f12d747b02d00324837077d_address};

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .nonce = std::numeric_limits<uint64_t>::max()}}}}}),
        Code{},
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message m{
        .kind = vm::CallKind::Create,
        .gas = 20'000,
        .sender = from,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };
    uint256_t const v{70'000'000};
    m.value = store_be_as<bytes32_t>(v);

    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});
    auto const result =
        execute_create_message<typename TestFixture::Trait>(&h, s, m);

    EXPECT_FALSE(s.account_exists(new_addr));
    EXPECT_EQ(result.status_code, CallStatus::ArgumentOutOfRange);
}

TYPED_TEST(TraitsTest, static_precompile_execution)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0x5353535353535353535353535353535353535353_address};
    static constexpr auto code_address{
        0x0000000000000000000000000000000000000004_address};

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    commit_sequential(
        tdb,
        StateDeltas(
            {{code_address,
              StateDelta{.account = {std::nullopt, Account{.nonce = 4}}}},
             {from,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 15'000}}}}}),
        Code{},
        BlockHeader{});
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{from});

    static constexpr char data[] = "hello world";
    static constexpr auto data_size = sizeof(data);

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .gas = 400,
        .recipient = code_address,
        .sender = from,
        .input_data = reinterpret_cast<unsigned char const *>(data),
        .input_size = data_size,
        .value = {},
        .code_address = code_address,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity()};

    auto const result =
        execute_call_message<typename TestFixture::Trait>(&h, s, m);

    EXPECT_EQ(result.status_code, CallStatus::Success);
    EXPECT_EQ(result.gas_left, 382);
    ASSERT_EQ(result.output_size, data_size);
    EXPECT_EQ(std::memcmp(result.output_data, m.input_data, data_size), 0);
    EXPECT_NE(result.output_data, m.input_data);
}

TYPED_TEST(TraitsTest, out_of_gas_static_precompile_execution)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0x5353535353535353535353535353535353535353_address};
    static constexpr auto code_address{
        0x0000000000000000000000000000000000000001_address};

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    commit_sequential(
        tdb,
        StateDeltas(
            {{code_address,
              StateDelta{.account = {std::nullopt, Account{.nonce = 6}}}},
             {from,
              StateDelta{
                  .account = {std::nullopt, Account{.balance = 15'000}}}}}),
        Code{},
        BlockHeader{});
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{from});

    static constexpr char data[] = "hello world";
    static constexpr auto data_size = sizeof(data);

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .gas = 100,
        .recipient = code_address,
        .sender = from,
        .input_data = reinterpret_cast<unsigned char const *>(data),
        .input_size = data_size,
        .value = {},
        .code_address = code_address,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity()};

    vm::Result const result =
        execute_call_message<typename TestFixture::Trait>(&h, s, m);

    EXPECT_EQ(result.status_code, CallStatus::OutOfGas);
}

// Checks that the CREATE opcode respects the configured max code size for the
// current chain.
TYPED_TEST(TraitsTest, create_op_max_initcode_size)
{
    static constexpr auto good_code_address{
        0xbebebebebebebebebebebebebebebebebebebebe_address};

    static constexpr auto bad_code_address{
        0xdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdf_address};

    static constexpr auto from{
        0x5353535353535353535353535353535353535353_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;

    // PUSH3 max_initcode_size(); PUSH0; PUSH0; CREATE
    uint8_t const good_code[] = {
        PUSH3(TestFixture::Trait::max_initcode_size()), 0x5f, 0x5f, 0xf0};
    auto const good_icode = vm::make_shared_intercode(good_code);
    auto const good_code_hash = to_bytes(keccak256(good_code));

    // PUSH3 max_initcode_size() + 1; PUSH0; PUSH0; CREATE
    uint8_t const bad_code[] = {
        PUSH3(TestFixture::Trait::max_initcode_size() + 1), 0x5f, 0x5f, 0xf0};
    auto const bad_icode = vm::make_shared_intercode(bad_code);
    auto const bad_code_hash = to_bytes(keccak256(bad_code));

    commit_sequential(
        tdb,
        StateDeltas({
            {good_code_address,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0xba1a9ce0ba1a9ce,
                          .code_hash = good_code_hash,
                      }}}},
            {bad_code_address,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0xba1a9ce0ba1a9ce,
                          .code_hash = bad_code_hash,
                      }}}},
        }),
        Code{
            {good_code_hash, good_icode},
            {bad_code_hash, bad_icode},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;

    auto s = State{bs, Incarnation{0, 0}};

    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{from});

    // Initcode fits inside size limit
    if constexpr (
        TestFixture::Trait::max_initcode_size() <
        std::numeric_limits<size_t>::max()) {
        static_assert(TestFixture::Trait::max_initcode_size() < 0xFFFFFF);
        auto msg_memory = vm.message_memory_ref();
        vm::Message const m{
            .kind = vm::CallKind::Call,
            .gas = 1'000'000,
            .recipient = good_code_address,
            .sender = from,
            .code_address = good_code_address,
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};

        auto const result =
            execute_call_message<typename TestFixture::Trait>(&h, s, m);
        ASSERT_EQ(result.status_code, CallStatus::Success);
    }

    // Initcode doesn't fit inside size limit
    if constexpr (
        TestFixture::Trait::max_initcode_size() <
        std::numeric_limits<size_t>::max()) {
        auto msg_memory = vm.message_memory_ref();
        vm::Message const m{
            .kind = vm::CallKind::Call,
            .gas = 1'000'000,
            .recipient = bad_code_address,
            .sender = from,
            .code_address = bad_code_address,
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};

        auto const result =
            execute_call_message<typename TestFixture::Trait>(&h, s, m);
        ASSERT_EQ(result.status_code, CallStatus::OutOfGas);
    }
}

// Checks that the CREATE2 opcode respects the configured max code size for the
// current chain.
TYPED_TEST(TraitsTest, create2_op_max_initcode_size)
{
    static constexpr auto good_code_address{
        0xbebebebebebebebebebebebebebebebebebebebe_address};

    static constexpr auto bad_code_address{
        0xdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdf_address};

    static constexpr auto from{
        0x5353535353535353535353535353535353535353_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;

    // PUSH0; PUSH3 max_initcode_size(); PUSH0; PUSH0; CREATE2
    uint8_t const good_code[] = {
        0x5f, PUSH3(TestFixture::Trait::max_initcode_size()), 0x5f, 0x5f, 0xf5};
    auto const good_icode = vm::make_shared_intercode(good_code);
    auto const good_code_hash = to_bytes(keccak256(good_code));

    // PUSH0; PUSH3 max_initcode_size() + 1; PUSH0; PUSH0; CREATE2
    uint8_t const bad_code[] = {
        0x5f,
        PUSH3(TestFixture::Trait::max_initcode_size() + 1),
        0x5f,
        0x5f,
        0xf5};
    auto const bad_icode = vm::make_shared_intercode(bad_code);
    auto const bad_code_hash = to_bytes(keccak256(bad_code));

    commit_sequential(
        tdb,
        StateDeltas({
            {good_code_address,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0xba1a9ce0ba1a9ce,
                          .code_hash = good_code_hash,
                      }}}},
            {bad_code_address,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0xba1a9ce0ba1a9ce,
                          .code_hash = bad_code_hash,
                      }}}},
        }),
        Code{
            {good_code_hash, good_icode},
            {bad_code_hash, bad_icode},
        },
        BlockHeader{});

    BlockState bs{tdb, vm};
    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;

    auto s = State{bs, Incarnation{0, 0}};

    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{from});

    // Initcode fits inside size limit
    if constexpr (
        TestFixture::Trait::max_initcode_size() <
        std::numeric_limits<size_t>::max()) {
        static_assert(TestFixture::Trait::max_initcode_size() < 0xFFFFFF);
        auto msg_memory = vm.message_memory_ref();
        vm::Message const m{
            .kind = vm::CallKind::Call,
            .gas = 1'000'000,
            .recipient = good_code_address,
            .sender = from,
            .code_address = good_code_address,
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};

        auto const result =
            execute_call_message<typename TestFixture::Trait>(&h, s, m);
        ASSERT_EQ(result.status_code, CallStatus::Success);
    }

    // Initcode doesn't fit inside size limit
    if constexpr (
        TestFixture::Trait::max_initcode_size() <
        std::numeric_limits<size_t>::max()) {
        auto msg_memory = vm.message_memory_ref();
        vm::Message const m{
            .kind = vm::CallKind::Call,
            .gas = 1'000'000,
            .recipient = bad_code_address,
            .sender = from,
            .code_address = bad_code_address,
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};

        auto const result =
            execute_call_message<typename TestFixture::Trait>(&h, s, m);
        ASSERT_EQ(result.status_code, CallStatus::OutOfGas);
    }
}

TYPED_TEST(TraitsTest, deploy_contract_code_not_enough_of_gas)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Homestead);

    static constexpr auto a{0xbebebebebebebebebebebebebebebebebebebebe_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    commit_sequential(
        tdb,
        StateDeltas({{a, StateDelta{.account = {std::nullopt, Account{}}}}}),
        Code{},
        BlockHeader{});
    BlockState bs{tdb, vm};

    uint8_t const code[] = {0xde, 0xad, 0xbe, 0xef};
    // Successfully deploy code
    {
        State s{bs, Incarnation{0, 0}};
        static constexpr int64_t gas = 10'000;
        vm::Result r{CallStatus::Success, gas, 0, code, sizeof(code)};
        auto const r2 = deploy_contract_code<typename TestFixture::Trait>(
            s, a, std::move(r));
        EXPECT_EQ(r2.status_code, CallStatus::Success);
        EXPECT_EQ(r2.gas_left, gas - 200 * sizeof(code));
        EXPECT_EQ(r2.create_address, a);
        auto const icode = s.get_code(a)->intercode();
        EXPECT_EQ(
            byte_string_view(icode->code(), icode->size()),
            byte_string_view(code, sizeof(code)));
    }

    {
        State s{bs, Incarnation{0, 1}};
        vm::Result r{CallStatus::Success, 700, 0, code, sizeof(code)};
        auto const r2 = deploy_contract_code<typename TestFixture::Trait>(
            s, a, std::move(r));
        EXPECT_EQ(r2.gas_left, 700);
        // Fail to deploy code - out of gas (EIP-2)
        EXPECT_EQ(r2.status_code, CallStatus::OutOfGas);
        EXPECT_EQ(r2.create_address, 0x00_address);
    }
}

TYPED_TEST(TraitsTest, deploy_contract_code_max_code_size)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::SpuriousDragon);

    static constexpr auto a{0xbebebebebebebebebebebebebebebebebebebebe_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    commit_sequential(
        tdb,
        StateDeltas({{a, StateDelta{.account = {std::nullopt, Account{}}}}}),
        Code{},
        BlockHeader{});
    BlockState bs{tdb, vm};

    uint8_t const ptr[250000]{0x00};
    byte_string code{ptr, 250000};
    static_assert(TestFixture::Trait::max_code_size() < 250000);

    State s{bs, Incarnation{0, 0}};

    vm::Result r{
        CallStatus::Success,
        std::numeric_limits<int64_t>::max(),
        0,
        code.data(),
        code.size()};
    auto const r2 =
        deploy_contract_code<typename TestFixture::Trait>(s, a, std::move(r));
    EXPECT_EQ(r2.status_code, CallStatus::OutOfGas);
    EXPECT_EQ(r2.gas_left, 0);
    EXPECT_EQ(r2.create_address, 0x00_address);
}

TYPED_TEST(TraitsTest, deploy_contract_code_validation)
{
    static constexpr auto a{0xbebebebebebebebebebebebebebebebebebebebe_address};

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    commit_sequential(
        tdb,
        StateDeltas({{a, StateDelta{.account = {std::nullopt, Account{}}}}}),
        Code{},
        BlockHeader{});
    BlockState bs{tdb, vm};

    // EIP-3541 validation
    byte_string const illegal_code{0xef, 0x60};

    State s{bs, Incarnation{0, 0}};

    vm::Result r{
        CallStatus::Success,
        1'000,
        0,
        illegal_code.data(),
        illegal_code.size()};
    auto const r2 =
        deploy_contract_code<typename TestFixture::Trait>(s, a, std::move(r));
    if constexpr (!TestFixture::Trait::eip_3541_active()) {
        EXPECT_EQ(r2.status_code, CallStatus::Success);
        EXPECT_EQ(r2.create_address, a);
    }
    else {
        EXPECT_EQ(r2.status_code, CallStatus::ContractValidationFailure);
        EXPECT_EQ(r2.gas_left, 0);
        EXPECT_EQ(r2.create_address, 0x00_address);
    }
}

TYPED_TEST(TraitsTest, create_inside_delegated_call)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto eoa{
        0x00000000000000000000000000000000aaaaaaaa_address};

    static constexpr auto from{
        0x00000000000000000000000000000000bbbbbbbb_address};

    static constexpr auto delegated{
        0x00000000000000000000000000000000cccccccc_address};

    uint8_t eoa_code[23] = {0xEF, 0x01, 0x00};
    std::copy_n(delegated.bytes, 20, &eoa_code[3]);
    auto const eoa_icode = vm::make_shared_intercode(eoa_code);
    auto const eoa_code_hash = to_bytes(keccak256(eoa_code));

    // PUSH0; PUSH0; PUSH0; CREATE
    auto const delegated_code = from_hex("0x5F5F5FF0").value();
    auto const delegated_icode = vm::make_shared_intercode(delegated_code);
    auto const delegated_code_hash = to_bytes(keccak256(delegated_code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{eoa,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = eoa_code_hash,
                       }}}},
             {from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                       }}}},
             {delegated,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = delegated_code_hash,
                       }}}}}),
        Code{
            {eoa_code_hash, eoa_icode},
            {delegated_code_hash, delegated_icode},
        },
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .flags = std::to_underlying(vm::CallFlags::Delegated),
        .gas = 1'000'000,
        .recipient = eoa,
        .sender = from,
        .code_address = delegated,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});

    if constexpr (TestFixture::Trait::eip_7702_active()) {
        auto const result = h.call(m);
        // CREATE should fail on Monad chains and succeed on Ethereum chains
        if constexpr (TestFixture::Trait::can_create_inside_delegated()) {
            static_assert(TestFixture::is_evm_trait());
            EXPECT_EQ(result.status_code, CallStatus::Success);
        }
        else {
            static_assert(TestFixture::is_monad_trait());
            EXPECT_EQ(result.status_code, CallStatus::Failure);
        }
    }
}

TYPED_TEST(TraitsTest, create2_inside_delegated_call_via_delegatecall)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    // `eoa` 7702-delegates its code to `delegated`, which makes a DELEGATECALL
    // to `creator`, which eventually tries to CREATE a contract
    static constexpr auto eoa{
        0x00000000000000000000000000000000aaaaaaaa_address};

    static constexpr auto from{
        0x00000000000000000000000000000000bbbbbbbb_address};

    static constexpr auto delegated{
        0x00000000000000000000000000000000cccccccc_address};

    static constexpr auto creator{
        0x00000000000000000000000000000000dddddddd_address};

    uint8_t eoa_code[23] = {0xEF, 0x01, 0x00};
    std::copy_n(delegated.bytes, 20, &eoa_code[3]);
    auto const eoa_icode = vm::make_shared_intercode(eoa_code);
    auto const eoa_code_hash = to_bytes(keccak256(eoa_code));

    // Make a delegatecall to the creator contract, and fail execution if that
    // call failed.
    //
    // PUSH0; PUSH0; PUSH0; PUSH0; PUSH20 creator; GAS; DELEGATECALL;
    // PUSH1 0x1f; JUMPI; INVALID; JUMPDEST[1f]
    auto const delegated_code =
        from_hex(
            "5f5f5f5f7300000000000000000000000000000000dddddddd5af4601f57fe5b")
            .value();
    auto const delegated_icode = vm::make_shared_intercode(delegated_code);
    auto const delegated_code_hash = to_bytes(keccak256(delegated_code));

    // PUSH0; PUSH0; PUSH0; PUSH0; CREATE2
    auto const creator_code = from_hex("0x5F5F5F5FF5").value();
    auto const creator_icode = vm::make_shared_intercode(creator_code);
    auto const creator_code_hash = to_bytes(keccak256(creator_code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{eoa,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = eoa_code_hash,
                       }}}},
             {from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                       }}}},
             {delegated,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = delegated_code_hash,
                       }}}},
             {creator,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = creator_code_hash,
                       }}}}}),
        Code{
            {eoa_code_hash, eoa_icode},
            {delegated_code_hash, delegated_icode},
            {creator_code_hash, creator_icode},
        },
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .flags = std::to_underlying(vm::CallFlags::Delegated),
        .gas = 1'000'000,
        .recipient = eoa,
        .sender = from,
        .code_address = delegated,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});

    if constexpr (TestFixture::Trait::eip_7702_active()) {
        auto const result = h.call(m);
        // CREATE2 should fail on Monad chains and succeed on Ethereum chains
        if constexpr (TestFixture::Trait::can_create_inside_delegated()) {
            static_assert(TestFixture::is_evm_trait());
            EXPECT_EQ(result.status_code, CallStatus::Success);
        }
        else {
            static_assert(TestFixture::is_monad_trait());
            EXPECT_EQ(result.status_code, CallStatus::Failure);
        }
    }
}

TYPED_TEST(TraitsTest, nested_call_to_delegated_precompile)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    // `from` calls `contract`, which delegatecalls `eoa`, which has delegated
    // its code to a precompile.
    static constexpr auto eoa{
        0x00000000000000000000000000000000aaaaaaaa_address};

    static constexpr auto from{
        0x00000000000000000000000000000000bbbbbbbb_address};

    static constexpr auto contract{
        0x00000000000000000000000000000000cccccccc_address};

    // Delegated to ecRecover
    auto const eoa_code =
        from_hex("0xEF01000000000000000000000000000000000000000001").value();
    auto const eoa_icode = vm::make_shared_intercode(eoa_code);
    auto const eoa_code_hash = to_bytes(keccak256(eoa_code));

    // Make a delegatecall to the EOA account with 100 gas, and fail execution
    // if that call failed.
    //
    // PUSH0; PUSH0; PUSH0; PUSH0; PUSH20 eoa; PUSH1 100; DELEGATECALL;
    // PUSH1 0x20; JUMPI; INVALID; JUMPDEST[20]
    auto const contract_code =
        from_hex("5f5f5f5f7300000000000000000000000000000000aaaaaaaa6064f"
                 "4602057fe5b")
            .value();
    auto const contract_icode = vm::make_shared_intercode(contract_code);
    auto const contract_code_hash = to_bytes(keccak256(contract_code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{eoa,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = eoa_code_hash,
                       }}}},
             {from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                       }}}},
             {contract,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = contract_code_hash,
                       }}}}}),
        Code{
            {eoa_code_hash, eoa_icode},
            {contract_code_hash, contract_icode},
        },
        BlockHeader{});

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .gas = 1'000'000,
        .recipient = contract,
        .sender = from,
        .code_address = contract,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };

    if constexpr (TestFixture::Trait::eip_7702_active()) {
        BlockHashBufferFinalized const block_hash_buffer;
        NoopCallTracer call_tracer;
        Transaction const tx{};
        auto const chain_ctx =
            ChainContext<typename TestFixture::Trait>::debug_empty();
        uint256_t base_fee{0};
        trace::StateTracer noop_state_tracer = std::monostate{};
        StateHost<typename TestFixture::Trait> h{
            call_tracer,
            noop_state_tracer,
            EMPTY_TX_CONTEXT,
            block_hash_buffer,
            s,
            tx,
            base_fee,
            0,
            chain_ctx};
        init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});

        auto const result = h.call(m);

        EXPECT_EQ(result.status_code, CallStatus::Success);
    }
}

TYPED_TEST(TraitsTest, cold_account_access)
{
    static_assert(TestFixture::Trait::evm_rev() >= EvmRevision::Berlin);

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    static constexpr auto from{
        0x00000000000000000000000000000000bbbbbbbb_address};

    static constexpr auto contract{
        0x00000000000000000000000000000000cccccccc_address};

    // push cold address; BALANCE
    auto const code =
        from_hex("0x7300000000000000000000000000000000aaaaaaaa31").value();
    auto const icode = vm::make_shared_intercode(code);
    auto const code_hash = to_bytes(keccak256(code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{from,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                       }}}},
             {contract,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .code_hash = code_hash,
                       }}}}}),
        Code{
            {code_hash, icode},
        },
        BlockHeader{});

    constexpr auto gas_limit = 1'000'000;

    auto msg_memory = vm.message_memory_ref();
    vm::Message const m{
        .kind = vm::CallKind::Call,
        .gas = gas_limit,
        .recipient = contract,
        .sender = from,
        .code_address = contract,
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity(),
    };

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;
    Transaction tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<typename TestFixture::Trait>(s, h, Address{m.sender});
    auto const result = h.call(m);
    auto const gas_used = gas_limit - result.gas_left;

    constexpr auto balance_gas = [] {
        if constexpr (TestFixture::is_monad_trait()) {
            if constexpr (TestFixture::Trait::monad_pricing_version() >= 1) {
                return 10100;
            }
            else {
                return 2600;
            }
        }
        else {
            return 2600;
        }
    }();

    EXPECT_EQ(result.status_code, CallStatus::Success);
    EXPECT_EQ(gas_used, balance_gas + 3); // +3 for PUSH20
}

TYPED_TEST(TraitsTest, defensive_delegation_check)
{
    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    vm::VM vm;
    BlockState bs{tdb, vm};
    State s{bs, Incarnation{0, 0}};

    BlockHashBufferFinalized const block_hash_buffer;
    NoopCallTracer call_tracer;

    static constexpr auto falsely_delegated_1{
        0x00000000000000000000000000000000aaaaaaaa_address};

    static constexpr auto falsely_delegated_2{
        0x00000000000000000000000000000000bbbbbbbb_address};

    static constexpr auto falsely_delegated_3{
        0x00000000000000000000000000000000cccccccc_address};

    static constexpr auto correctly_delegated{
        0x00000000000000000000000000000000dddddddd_address};

    uint8_t const bad_code[50] = {0xEF, 0x01, 0x00, 0xFE};
    auto const bad_icode = vm::make_shared_intercode(bad_code);
    auto const bad_code_hash = to_bytes(keccak256(bad_code));

    uint8_t bad_code2[24] = {0xEF, 0x01, 0x00};
    bad_code2[23] = 0xAA;
    auto const bad_icode2 = vm::make_shared_intercode(bad_code2);
    auto const bad_code_hash2 = to_bytes(keccak256(bad_code2));

    uint8_t const short_code[3] = {0xEF, 0x01, 0x00};
    auto const short_icode = vm::make_shared_intercode(short_code);
    auto const short_code_hash = to_bytes(keccak256(short_code));

    uint8_t good_code[23] = {0xEF, 0x01, 0x00};
    std::memcpy(&good_code[3], falsely_delegated_3.bytes, sizeof(Address));
    auto const good_icode = vm::make_shared_intercode(good_code);
    auto const good_code_hash = to_bytes(keccak256(good_code));

    commit_sequential(
        tdb,
        StateDeltas(
            {{falsely_delegated_1,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = short_code_hash,
                       }}}},
             {falsely_delegated_2,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = bad_code_hash2,
                       }}}},
             {falsely_delegated_3,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = bad_code_hash,
                       }}}},
             {correctly_delegated,
              StateDelta{
                  .account =
                      {std::nullopt,
                       Account{
                           .balance = 10'000'000'000,
                           .code_hash = good_code_hash,
                       }}}}}),
        Code{
            {bad_code_hash, bad_icode},
            {bad_code_hash2, bad_icode2},
            {short_code_hash, short_icode},
            {good_code_hash, good_icode}},
        BlockHeader{});

    Transaction const tx{};
    auto const chain_ctx =
        ChainContext<typename TestFixture::Trait>::debug_empty();
    uint256_t base_fee{0};
    trace::StateTracer noop_state_tracer = std::monostate{};
    StateHost<typename TestFixture::Trait> const h{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        s,
        tx,
        base_fee,
        0,
        chain_ctx};

    auto const d1 = h.resolve_delegation(falsely_delegated_1);
    EXPECT_FALSE(d1.has_value());
    auto const d2 = h.resolve_delegation(falsely_delegated_2);
    EXPECT_FALSE(d2.has_value());
    auto const d3 = h.resolve_delegation(falsely_delegated_3);
    EXPECT_FALSE(d3.has_value());
    auto const d4 = h.resolve_delegation(correctly_delegated);
    EXPECT_TRUE(d4.has_value());
    EXPECT_EQ(d4.value(), falsely_delegated_3);
}

TEST(ExecuteMessage, CallFailuresDoNotReadUnresolvedCalleeCode)
{
    using namespace monad::vm::utils;
    using enum vm::compiler::EvmOpCode;

    using CallTraits = EvmTraits<EvmRevision::Prague>;
    constexpr auto address = 0x00000000000000000000000000000000deadbeef_address;

    struct Case
    {
        vm::compiler::EvmOpCode opcode;
        uint32_t flags;
        int64_t gas;
        CallStatus status;
    };

    // Seven pushes cost 16 gas; CALL/CALLCODE have a 100-gas base cost.
    // Leave exactly 8,999 gas for the 9,000-gas value-transfer charge.
    constexpr int64_t insufficient_gas = 16 + 100 + 8'999;
    for (auto const &c : std::array{
             Case{CALL, 0, insufficient_gas, CallStatus::OutOfGas},
             Case{CALLCODE, 0, insufficient_gas, CallStatus::OutOfGas},
             Case{
                 CALL,
                 std::to_underlying(vm::CallFlags::Static),
                 100'000,
                 CallStatus::Failure}}) {
        SCOPED_TRACE(static_cast<unsigned>(c.opcode));
        SCOPED_TRACE(c.flags);

        // <opcode>(gas=0, address, value=1, 0, 0, 0, 0); STOP
        auto eb = evm_as::EvmBuilder<CallTraits>{};
        eb.push0()
            .push0()
            .push0()
            .push0()
            .push(1)
            .push(address)
            .push0()
            .ins(c.opcode)
            .stop();
        ASSERT_TRUE(evm_as::validate(eb));
        std::vector<uint8_t> code;
        evm_as::compile(eb, code);

        for (bool const warm : {false, true}) {
            SCOPED_TRACE(warm);
            vm::VM vm;
            UnresolvedCallHost host;
            if (warm) {
                EXPECT_EQ(host.access_account(address), AccessStatus::Cold);
            }
            vm::test::TestMessage msg;
            msg->kind = vm::CallKind::Call;
            msg->flags = c.flags;
            msg->gas = c.gas + (warm ? 0 : CallTraits::cold_account_cost());
            auto const result =
                vm.execute_bytecode<CallTraits>(host, &*msg, code);
            EXPECT_EQ(result.status_code, c.status);
            EXPECT_EQ(host.code_reads, 0);
            EXPECT_TRUE(host.recorded_calls.empty());
            EXPECT_EQ(host.recorded_account_accesses.size(), warm ? 2 : 1);
            EXPECT_TRUE(host.accounts.empty());
        }
    }
}

TEST(ExecuteMessage, FailedDepthZeroCallPreservesStatusOnReserveDip)
{
    using namespace monad::vm::utils;
    using Trait = MonadTraits<MONAD_NINE>;
    static_assert(Trait::reserve_balance_active());
    static_assert(Trait::eip_7702_active());

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;
    static constexpr auto delegated_eoa =
        0x0000000000000000000000000000000022222222_address;
    static constexpr auto contract =
        0x0000000000000000000000000000000033333333_address;
    static constexpr auto helper =
        0x0000000000000000000000000000000044444444_address;

    static constexpr int64_t low_gas_limit = 8'100'000;
    static constexpr int64_t high_gas_limit = 20'000'000;
    static constexpr uint64_t keccak_size = 0x100000;
    static constexpr uint64_t keccak_iters = 50;

    auto const delegated_eoa_code =
        from_hex("0xef01000000000000000000000000000000000033333333").value();
    auto const delegated_eoa_code_hash =
        to_bytes(keccak256(delegated_eoa_code));
    auto const delegated_eoa_icode =
        vm::make_shared_intercode(delegated_eoa_code);

    auto const helper_eb =
        evm_as::EvmBuilder<Trait>{}
            .calldatasize()
            .jumpi("repay")
            .stop()
            .jumpdest("repay")
            .call(100'000, delegated_eoa, 5_ether, 0, 0, 0, 0)
            .pop()
            .stop();
    ASSERT_TRUE(evm_as::validate(helper_eb));
    std::vector<uint8_t> helper_bytes{};
    evm_as::compile(helper_eb, helper_bytes);
    byte_string_view const helper_view{
        helper_bytes.data(), helper_bytes.size()};
    auto const helper_code_hash = to_bytes(keccak256(helper_view));
    auto const helper_icode = vm::make_shared_intercode(helper_view);

    auto const contract_eb =
        evm_as::EvmBuilder<Trait>{}
            .callvalue()
            .jumpi("accept")
            .call(100'000, helper, 5_ether, 0, 0, 0, 0)
            .pop()
            // Burn ~9.83M gas via 50x KECCAK256(0, 1 MiB) so 8.1M hits OOG
            // while 20M completes and repays delegated_eoa.
            .push(keccak_iters)
            .jumpdest("burn")
            .push(keccak_size)
            .push0()
            .sha3()
            .pop()
            .push(1)
            .swap1()
            .sub()
            .dup1()
            .jumpi("burn")
            .pop()
            .call(100'000, helper, 0, 0, 1, 0, 0)
            .pop()
            .jumpdest("accept")
            .stop();
    ASSERT_TRUE(evm_as::validate(contract_eb));
    std::vector<uint8_t> contract_bytes{};
    evm_as::compile(contract_eb, contract_bytes);
    byte_string_view const contract_view{
        contract_bytes.data(), contract_bytes.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_view));
    auto const contract_icode = vm::make_shared_intercode(contract_view);

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account = {std::nullopt, Account{.balance = 100_ether}}}},
            {delegated_eoa,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 7_ether,
                          .code_hash = delegated_eoa_code_hash}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.code_hash = contract_code_hash}}}},
            {helper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 10_ether,
                          .code_hash = helper_code_hash}}}}},
        Code{
            {delegated_eoa_code_hash, delegated_eoa_icode},
            {contract_code_hash, contract_icode},
            {helper_code_hash, helper_icode}},
        BlockHeader{});

    vm::VM vm;
    BlockState bs{tdb, vm};
    BlockHashBufferFinalized const block_hash_buffer;
    std::vector<Address> const senders{sender};
    std::vector<std::vector<std::optional<Address>>> const authorities{{}};
    ankerl::unordered_dense::segmented_set<Address> const empty_set{};
    ankerl::unordered_dense::segmented_set<Address> const
        senders_and_authorities{sender};
    ChainContext<Trait> const chain_ctx{
        .grandparent_senders_and_authorities = empty_set,
        .parent_senders_and_authorities = empty_set,
        .senders_and_authorities = senders_and_authorities,
        .senders = senders,
        .authorities = authorities};

    auto run_with_gas = [&](int64_t const gas) {
        State state{bs, Incarnation{0, 1}};
        NoopCallTracer call_tracer;
        trace::StateTracer noop_state_tracer = std::monostate{};
        Transaction const tx{
            .gas_limit = static_cast<uint64_t>(gas), .to = delegated_eoa};
        uint256_t const base_fee{0};
        StateHost<Trait> host{
            call_tracer,
            noop_state_tracer,
            EMPTY_TX_CONTEXT,
            block_hash_buffer,
            state,
            tx,
            base_fee,
            0,
            chain_ctx};
        init_rb_for_test<Trait>(state, host, sender);
        auto msg_memory = vm.message_memory_ref();
        vm::Message const msg{
            .kind = vm::CallKind::Call,
            .flags = std::to_underlying(vm::CallFlags::Delegated),
            .depth = 0,
            .gas = gas,
            .recipient = delegated_eoa,
            .sender = sender,
            .code_address = contract,
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};
        auto res = execute_call_message<Trait>(&host, state, msg);
        EXPECT_EQ(state.get_balance(delegated_eoa), 7_ether);
        return res;
    };

    auto const low_res = run_with_gas(low_gas_limit);
    EXPECT_EQ(low_res.status_code, CallStatus::OutOfGas);

    auto const high_res = run_with_gas(high_gas_limit);
    EXPECT_EQ(high_res.status_code, CallStatus::Success);
}

TEST(ExecuteMessage, FailedDepthZeroCreatePreservesStatusOnReserveDip)
{
    using namespace monad::vm::utils;
    using Trait = MonadTraits<MONAD_NINE>;
    static_assert(Trait::reserve_balance_active());
    static_assert(Trait::eip_7702_active());

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;
    static constexpr auto delegated_eoa =
        0x0000000000000000000000000000000022222222_address;
    static constexpr auto contract =
        0x0000000000000000000000000000000033333333_address;
    static constexpr auto helper =
        0x0000000000000000000000000000000044444444_address;

    static constexpr int64_t low_gas_limit = 8'100'000;
    static constexpr int64_t high_gas_limit = 20'000'000;
    static constexpr uint64_t keccak_size = 0x100000;
    static constexpr uint64_t keccak_iters = 50;

    auto const delegated_eoa_code =
        from_hex("0xef01000000000000000000000000000000000033333333").value();
    auto const delegated_eoa_code_hash =
        to_bytes(keccak256(delegated_eoa_code));
    auto const delegated_eoa_icode =
        vm::make_shared_intercode(delegated_eoa_code);

    auto const helper_eb =
        evm_as::EvmBuilder<Trait>{}
            .calldatasize()
            .jumpi("repay")
            .stop()
            .jumpdest("repay")
            .call(100'000, delegated_eoa, 5_ether, 0, 0, 0, 0)
            .pop()
            .stop();
    ASSERT_TRUE(evm_as::validate(helper_eb));
    std::vector<uint8_t> helper_bytes{};
    evm_as::compile(helper_eb, helper_bytes);
    byte_string_view const helper_view{
        helper_bytes.data(), helper_bytes.size()};
    auto const helper_code_hash = to_bytes(keccak256(helper_view));
    auto const helper_icode = vm::make_shared_intercode(helper_view);

    auto const contract_eb = evm_as::EvmBuilder<Trait>{}
                                 .callvalue()
                                 .jumpi("accept")
                                 .call(100'000, helper, 5_ether, 0, 0, 0, 0)
                                 .pop()
                                 .jumpdest("accept")
                                 .stop();
    ASSERT_TRUE(evm_as::validate(contract_eb));
    std::vector<uint8_t> contract_bytes{};
    evm_as::compile(contract_eb, contract_bytes);
    byte_string_view const contract_view{
        contract_bytes.data(), contract_bytes.size()};
    auto const contract_code_hash = to_bytes(keccak256(contract_view));
    auto const contract_icode = vm::make_shared_intercode(contract_view);

    auto const initcode_eb = evm_as::EvmBuilder<Trait>{}
                                 .call(100'000, delegated_eoa, 0, 0, 0, 0, 0)
                                 .pop()
                                 .push(keccak_iters)
                                 .jumpdest("burn")
                                 .push(keccak_size)
                                 .push0()
                                 .sha3()
                                 .pop()
                                 .push(1)
                                 .swap1()
                                 .sub()
                                 .dup1()
                                 .jumpi("burn")
                                 .pop()
                                 .call(100'000, helper, 0, 0, 1, 0, 0)
                                 .pop()
                                 .stop();
    ASSERT_TRUE(evm_as::validate(initcode_eb));
    std::vector<uint8_t> initcode_bytes{};
    evm_as::compile(initcode_eb, initcode_bytes);

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account = {std::nullopt, Account{.balance = 100_ether}}}},
            {delegated_eoa,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 7_ether,
                          .code_hash = delegated_eoa_code_hash}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.code_hash = contract_code_hash}}}},
            {helper,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 10_ether,
                          .code_hash = helper_code_hash}}}}},
        Code{
            {delegated_eoa_code_hash, delegated_eoa_icode},
            {contract_code_hash, contract_icode},
            {helper_code_hash, helper_icode}},
        BlockHeader{});

    vm::VM vm;
    BlockState bs{tdb, vm};
    BlockHashBufferFinalized const block_hash_buffer;
    std::vector<Address> const senders{sender};
    std::vector<std::vector<std::optional<Address>>> const authorities{{}};
    ankerl::unordered_dense::segmented_set<Address> const empty_set{};
    ankerl::unordered_dense::segmented_set<Address> const
        senders_and_authorities{sender};
    ChainContext<Trait> const chain_ctx{
        .grandparent_senders_and_authorities = empty_set,
        .parent_senders_and_authorities = empty_set,
        .senders_and_authorities = senders_and_authorities,
        .senders = senders,
        .authorities = authorities};

    auto run_with_gas = [&](int64_t const gas) {
        State state{bs, Incarnation{0, 1}};
        NoopCallTracer call_tracer;
        trace::StateTracer noop_state_tracer = std::monostate{};
        Transaction const tx{
            .gas_limit = static_cast<uint64_t>(gas),
            .to = std::nullopt,
            .data = byte_string{initcode_bytes.data(), initcode_bytes.size()}};
        uint256_t const base_fee{0};
        StateHost<Trait> host{
            call_tracer,
            noop_state_tracer,
            EMPTY_TX_CONTEXT,
            block_hash_buffer,
            state,
            tx,
            base_fee,
            0,
            chain_ctx};
        init_rb_for_test<Trait>(state, host, sender);
        auto msg_memory = vm.message_memory_ref();
        vm::Message const msg{
            .kind = vm::CallKind::Create,
            .depth = 0,
            .gas = gas,
            .sender = sender,
            .input_data = initcode_bytes.data(),
            .input_size = initcode_bytes.size(),
            .memory_handle = msg_memory.get(),
            .memory = msg_memory.get(),
            .memory_capacity = vm.message_memory_capacity()};
        auto res = execute_create_message<Trait>(&host, state, msg);
        EXPECT_EQ(state.get_balance(delegated_eoa), 7_ether);
        return res;
    };

    auto const low_res = run_with_gas(low_gas_limit);
    EXPECT_EQ(low_res.status_code, CallStatus::OutOfGas);

    auto const high_res = run_with_gas(high_gas_limit);
    EXPECT_EQ(high_res.status_code, CallStatus::Success);
}

TEST(ExecuteMessage, DepthZeroCreateReserveBalancePreservesGasLeft)
{
    using namespace monad::vm::utils;
    using Trait = MonadTraits<MONAD_NINE>;
    static_assert(Trait::reserve_balance_active());
    static_assert(Trait::eip_7702_active());

    static constexpr auto sender =
        0x0000000000000000000000000000000011111111_address;
    static constexpr auto delegated_eoa =
        0x0000000000000000000000000000000022222222_address;
    static constexpr auto contract =
        0x0000000000000000000000000000000033333333_address;
    static constexpr auto recipient =
        0x0000000000000000000000000000000044444444_address;

    auto const delegated_eoa_code =
        from_hex("0xef01000000000000000000000000000000000033333333").value();
    auto const delegated_eoa_code_hash =
        to_bytes(keccak256(delegated_eoa_code));
    auto const delegated_eoa_icode =
        vm::make_shared_intercode(delegated_eoa_code);

    auto const contract_code =
        from_hex("0x5f5f5f5f674563918244f40000730000000000000000000000000"
                 "0000000444444445af1")
            .value();
    auto const contract_code_hash = to_bytes(keccak256(contract_code));
    auto const contract_icode = vm::make_shared_intercode(contract_code);

    auto const initcode_eb = evm_as::EvmBuilder<Trait>{}
                                 .call(100'000, delegated_eoa, 0, 0, 0, 0, 0)
                                 .pop()
                                 .stop();
    ASSERT_TRUE(evm_as::validate(initcode_eb));
    std::vector<uint8_t> initcode_bytes{};
    evm_as::compile(initcode_eb, initcode_bytes);

    mpt::Db db{std::make_unique<InMemoryMachine>()};
    db_t tdb{db};
    commit_sequential(
        tdb,
        StateDeltas{
            {sender,
             StateDelta{
                 .account = {std::nullopt, Account{.balance = 100_ether}}}},
            {delegated_eoa,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 7_ether,
                          .code_hash = delegated_eoa_code_hash}}}},
            {contract,
             StateDelta{
                 .account =
                     {std::nullopt, Account{.code_hash = contract_code_hash}}}},
            {recipient, StateDelta{.account = {std::nullopt, Account{}}}}},
        Code{
            {delegated_eoa_code_hash, delegated_eoa_icode},
            {contract_code_hash, contract_icode}},
        BlockHeader{});

    vm::VM vm;
    BlockState bs{tdb, vm};
    BlockHashBufferFinalized const block_hash_buffer;
    State state{bs, Incarnation{0, 1}};
    std::vector<Address> const senders{sender};
    std::vector<std::vector<std::optional<Address>>> const authorities{{}};
    ankerl::unordered_dense::segmented_set<Address> const empty_set{};
    ankerl::unordered_dense::segmented_set<Address> const
        senders_and_authorities{sender};
    ChainContext<Trait> const chain_ctx{
        .grandparent_senders_and_authorities = empty_set,
        .parent_senders_and_authorities = empty_set,
        .senders_and_authorities = senders_and_authorities,
        .senders = senders,
        .authorities = authorities};

    static constexpr int64_t msg_gas = 200'000;
    Transaction const tx{
        .gas_limit = static_cast<uint64_t>(msg_gas),
        .to = std::nullopt,
        .data = byte_string{initcode_bytes.data(), initcode_bytes.size()}};
    std::vector<CallFrame> call_frames;
    CallTracer call_tracer{tx, call_frames};
    trace::StateTracer noop_state_tracer = std::monostate{};
    uint256_t const base_fee{0};
    StateHost<Trait> host{
        call_tracer,
        noop_state_tracer,
        EMPTY_TX_CONTEXT,
        block_hash_buffer,
        state,
        tx,
        base_fee,
        0,
        chain_ctx};
    init_rb_for_test<Trait>(state, host, sender);

    auto msg_memory = vm.message_memory_ref();
    vm::Message const msg{
        .kind = vm::CallKind::Create,
        .depth = 0,
        .gas = msg_gas,
        .sender = sender,
        .input_data = initcode_bytes.data(),
        .input_size = initcode_bytes.size(),
        .memory_handle = msg_memory.get(),
        .memory = msg_memory.get(),
        .memory_capacity = vm.message_memory_capacity()};

    auto const result = execute_create_message<Trait>(&host, state, msg);
    EXPECT_EQ(result.status_code, CallStatus::ReserveBalanceViolation);
    EXPECT_GT(result.gas_left, 0);
    EXPECT_LT(result.gas_left, msg_gas);
    EXPECT_EQ(result.gas_refund, 0);
    EXPECT_EQ(state.get_balance(delegated_eoa), 7_ether);

    ASSERT_FALSE(call_frames.empty());
    EXPECT_EQ(call_frames[0].status, CallStatus::ReserveBalanceViolation);
    EXPECT_EQ(
        call_frames[0].gas_used,
        static_cast<uint64_t>(msg_gas - result.gas_left));
}

#undef PUSH3
