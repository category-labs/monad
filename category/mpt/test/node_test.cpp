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

#include <category/core/byte_string.hpp>
#include <category/core/hex.hpp>
#include <category/core/test_util/gtest_signal_stacktrace_printer.hpp> // NOLINT
#include <category/mpt/compute.hpp>
#include <category/mpt/nibbles_view.hpp>
#include <category/mpt/node.hpp>

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>

using namespace monad::mpt;
using namespace monad::literals;

struct DummyCompute final : Compute
{
    // hash length = 1
    virtual unsigned compute_node_data_len(
        std::span<ChildData> const children, uint16_t const, NibblesView const,
        std::optional<monad::byte_string_view> const value) override
    {
        if (!value.has_value()) {
            return 0;
        }
        unsigned len = 0;
        for (auto const &i : children) {
            len += i.len;
        }
        return len >= 32 ? 32 : len;
    }

    virtual unsigned set_node_data(unsigned char *, unsigned) override
    {
        return 0;
    }

    virtual unsigned compute(unsigned char *const buffer, Node const &) override
    {
        buffer[0] = 0xa;
        return 1;
    }
};

auto const value = 0x12345678_bytes;
auto const path = 0xabcdabcdabcdabcd_bytes;

TEST(NodeTest, leaf)
{
    NibblesView const path1{1, 10, path.data()};
    Node::SharedPtr const node{make_node(0, {}, path1, value, {}, 0)};

    EXPECT_EQ(node->mask, 0);
    EXPECT_EQ(node->value(), value);
    EXPECT_EQ(node->path_nibble_view(), path1);
    EXPECT_EQ(node->get_mem_size(), 40);
    EXPECT_EQ(node->get_disk_size(), 29);
}

TEST(NodeTest, leaf_single_branch)
{
    DummyCompute comp{};
    NibblesView const path1{12, 16, path.data()};

    ChildData children[1];
    children[0].len = 1;
    children[0].data[0] = 0xa;
    children[0].branch = 0xc;
    children[0].ptr = make_node(0, {}, path1, value, {}, 0);
    NibblesView const path2{1, 10, path.data()};
    uint16_t const mask = 1u << 0xc;
    Node::SharedPtr const node{
        create_node_with_children(comp, mask, children, path2, value, 0)};

    EXPECT_EQ(node->value(), value);
    EXPECT_EQ(node->path_nibble_view(), path2);
    EXPECT_EQ(node->bitpacked.data_len, 1);
    EXPECT_EQ(node->get_mem_size(), 88);
    EXPECT_EQ(node->get_disk_size(), 57);
}

TEST(NodeTest, leaf_multiple_branches)
{
    DummyCompute comp{};
    NibblesView const path1{12, 16, path.data()};

    ChildData children[2] = {ChildData{.len = 1}, ChildData{.len = 1}};
    children[0].data[0] = 0xa;
    children[1].data[0] = 0xa;
    children[0].branch = 0xa;
    children[1].branch = 0xc;
    children[0].ptr = make_node(0, {}, path1, value, {}, 0);
    children[1].ptr = make_node(0, {}, path1, value, {}, 0);

    NibblesView const path2{1, 10, path.data()};
    uint16_t const mask = (1u << 0xa) | (1u << 0xc);
    Node::SharedPtr const node{
        create_node_with_children(comp, mask, children, path2, value, 0)};

    EXPECT_EQ(node->value(), value);
    EXPECT_EQ(node->path_nibble_view(), path2);
    EXPECT_EQ(node->bitpacked.data_len, 2);
    EXPECT_EQ(node->get_mem_size(), 144);
    EXPECT_EQ(node->get_disk_size(), 85);
}

TEST(NodeTest, branch_node)
{
    DummyCompute comp{};
    NibblesView const path1{12, 16, path.data()};

    ChildData children[2] = {ChildData{.len = 1}, ChildData{.len = 1}};
    children[0].data[0] = 0xa;
    children[1].data[0] = 0xa;
    children[0].branch = 0xa;
    children[1].branch = 0xc;
    children[0].ptr = make_node(0, {}, path1, value, {}, 0);
    children[1].ptr = make_node(0, {}, path1, value, {}, 0);

    NibblesView const path2{1, 1, path.data()}; // path2 is empty
    uint16_t const mask = (1u << 0xa) | (1u << 0xc);
    Node::SharedPtr const node{create_node_with_children(
        comp, mask, children, path2, std::nullopt, 0)};

    EXPECT_EQ(node->value_len, 0);
    EXPECT_EQ(node->bitpacked.data_len, 0);
    EXPECT_EQ(node->path_nibble_view(), path2);
    EXPECT_EQ(node->get_mem_size(), 128);
    EXPECT_EQ(node->get_disk_size(), 74);
}

TEST(NodeTest, extension_node)
{
    DummyCompute comp{};
    NibblesView const path1{12, 16, path.data()};

    ChildData children[2] = {ChildData{.len = 1}, ChildData{.len = 1}};
    children[0].data[0] = 0xa;
    children[1].data[0] = 0xa;
    children[0].branch = 0xa;
    children[1].branch = 0xc;
    children[0].ptr = make_node(0, {}, path1, value, {}, 0);
    children[1].ptr = make_node(0, {}, path1, value, {}, 0);

    NibblesView const path2{1, 10, path.data()};
    uint16_t const mask = (1u << 0xa) | (1u << 0xc);
    Node::SharedPtr const node{create_node_with_children(
        comp, mask, children, path2, std::nullopt, 0)};

    EXPECT_EQ(node->value_len, 0);
    EXPECT_EQ(node->path_nibble_view(), path2);
    EXPECT_EQ(node->bitpacked.data_len, 0);
    EXPECT_EQ(node->get_mem_size(), 136);
    EXPECT_EQ(node->get_disk_size(), 79);
}

TEST(NodeTest, super_large_node)
{
    DummyCompute const comp{};
    size_t const value_len = 255 * 1024 * 1024;
    monad::byte_string value(value_len, 0);
    Node::SharedPtr const node{make_node(0, {}, {}, value, {}, 0)};
    EXPECT_EQ(node->value_len, value_len);
    EXPECT_EQ(node->bitpacked.data_len, 0);
    EXPECT_EQ(
        node->get_mem_size(), value_len + sizeof(Node) + node_touched_size(0));
    EXPECT_EQ(
        node->get_disk_size(),
        value_len + sizeof(Node) + Node::disk_size_bytes);
}
