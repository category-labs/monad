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

#pragma once

#include <category/core/fiber/config.hpp>

#include <boost/fiber/future/promise.hpp>

#include <cstddef>
#include <exception>
#include <functional>
#include <memory>
#include <vector>

MONAD_FIBER_NAMESPACE_BEGIN

/// Runs task(i) for each index in [0, n), with priority(i) (the index by
/// default). Waits for every accepted task before rethrowing a submission
/// error or, if all submissions succeeded, the lowest-indexed task error.
/// The group must accept no task on a throwing submit. Do not call from a
/// fiber of the same group, since waiting on that group can deadlock.
template <typename Group, typename F, typename P = std::identity>
void run_all(
    Group &group, size_t const n, F const &task, P const &priority = {})
{
    if (n == 0) {
        return;
    }

    // A waiter can resume before the worker has returned from set_value()
    // or set_exception(). The worker must still own its promise then.
    auto const promises =
        std::make_shared<std::vector<boost::fibers::promise<void>>>(n);

    size_t submitted = 0;
    std::exception_ptr submit_error;
    try {
        for (; submitted < n; ++submitted) {
            group.submit(priority(submitted), [promises, i = submitted, &task] {
                std::exception_ptr task_error;
                try {
                    task(i);
                }
                catch (...) {
                    task_error = std::current_exception();
                }
                // Signal outside the catch, after all access to task.
                auto &promise = (*promises)[i];
                if (task_error) {
                    promise.set_exception(task_error);
                }
                else {
                    promise.set_value();
                }
            });
        }
    }
    catch (...) {
        submit_error = std::current_exception();
    }

    std::exception_ptr first_task_error;
    for (size_t i = 0; i < submitted; ++i) {
        auto const error = (*promises)[i].get_future().get_exception_ptr();
        if (error && !first_task_error) {
            first_task_error = error;
        }
    }
    if (submit_error) {
        std::rethrow_exception(submit_error);
    }
    if (first_task_error) {
        std::rethrow_exception(first_task_error);
    }
}

MONAD_FIBER_NAMESPACE_END
