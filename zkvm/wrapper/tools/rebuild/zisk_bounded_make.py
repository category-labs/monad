#!/usr/bin/env python3
"""Process-local GNU make shim for the pinned ZisK rebuild.

Serialize independent top-level make processes and bound their recipe jobs.
Recursive make inherits the first make's jobserver instead of starting another.
This changes scheduling only; no compiler flags or source files are changed.
ZISK_REAL_MAKE may name an absolute user-space GNU make executable; the default
remains /usr/bin/make. It must not point back to this shim or a copy of it.
"""
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def without_jobs(arguments):
    result = []
    index = 0
    while index < len(arguments):
        item = arguments[index]
        if item in ('-j', '--jobs'):
            if index + 1 < len(arguments) and arguments[index + 1].isdigit():
                index += 1
        elif re.fullmatch(r'-j[0-9]+', item) or item.startswith('--jobs='):
            pass
        elif item == '--':
            result.extend(arguments[index:])
            break
        elif item.startswith('MAKE='):
            raise ValueError('MAKE override would bypass the bounded wrapper')
        elif item.startswith('-') and not item.startswith('--') and 'j' in item[1:]:
            raise ValueError('use a standalone -j option, not a combined short option')
        else:
            result.append(item)
        index += 1
    return result


def real_make_path(wrapper):
    candidate = Path(os.environ.get('ZISK_REAL_MAKE', '/usr/bin/make'))
    if not candidate.is_absolute():
        raise ValueError('ZISK_REAL_MAKE must be an absolute executable path')
    candidate = candidate.resolve(strict=True)
    if not candidate.is_file() or not os.access(candidate, os.X_OK):
        raise ValueError('ZISK_REAL_MAKE must name an executable regular file')
    # The installed shim is a copy of this source. Reject that copy as well as
    # direct, symbolic-link, and hard-link aliases before either execution path.
    if candidate.samefile(wrapper) or (
        candidate.stat().st_size == wrapper.stat().st_size
        and candidate.read_bytes() == wrapper.read_bytes()
    ):
        raise ValueError('ZISK_REAL_MAKE points to the bounded make shim')
    return str(candidate)


def main():
    jobs = int(os.environ.get('ZISK_NATIVE_JOBS', '2'))
    if not 1 <= jobs <= 64:
        raise ValueError('ZISK_NATIVE_JOBS must be between 1 and 64')
    lock_path = Path(os.environ['ZISK_MAKE_LOCK']).resolve()
    wrapper_path = Path(__file__).resolve()
    wrapper = str(wrapper_path)
    real_make = real_make_path(wrapper_path)
    arguments = without_jobs(sys.argv[1:])
    nested = os.environ.get('ZISK_MAKE_SCOPE') == str(lock_path) and int(os.environ.get('MAKELEVEL', '0')) > 0
    # The MAKE variable keeps even recursive $(MAKE) calls on this bounded path.
    command = [real_make, f'MAKE={wrapper}', *arguments]
    if nested:
        # exec preserves the jobserver descriptors passed by GNU make. Removing
        # explicit child -j options prevents a second independent job pool.
        os.execv(real_make, command)
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        environment = dict(os.environ, ZISK_MAKE_SCOPE=str(lock_path))
        # Cargo's jobserver and ambient make options must not override this pool.
        for name in ('MAKEFLAGS', 'MFLAGS', 'GNUMAKEFLAGS'):
            environment.pop(name, None)
        command.insert(1, f'-j{jobs}')
        log_path = Path(os.environ['ZISK_MAKE_LOG'])
        log_path.parent.mkdir(parents=True, exist_ok=True)
        record = {'time_unix': time.time(), 'pid': os.getpid(), 'cwd': os.getcwd(),
                  'requested': sys.argv[1:], 'executed': command, 'jobs': jobs}
        with log_path.open('a') as log:
            log.write(json.dumps(record, sort_keys=True) + '\n')
            log.flush()
            completed = subprocess.run(command, env=environment)
            log.write(json.dumps({'pid': os.getpid(), 'exit_code': completed.returncode,
                                  'finished_unix': time.time()}, sort_keys=True) + '\n')
        raise SystemExit(completed.returncode)


if __name__ == '__main__':
    main()
