"""Run a raw execution-benchmarks/basic case through two public EVMC plugins."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def run(tool, vm, contract, calldata):
    # Cancun includes PUSH0. These raw microbenchmarks need no account state.
    command = [tool, "--vm", vm, "run", "--bench", "--rev", "12",
               "--gas", "150000000", "--input", "@" + str(calldata), "@" + str(contract)]
    report = subprocess.check_output(command, text=True)
    gas = re.search(r"^Gas used:\s*(\d+)$", report, re.M)
    output = re.search(r"^Output:[ \t]*([0-9a-fA-F]*)$", report, re.M)
    timing = re.search(r"^Time:\s*(\d+) ns \(avg of (\d+) iterations\)$", report, re.M)
    if ("WARNING!" in report or not re.search(r"^Result:[ \t]+success$", report, re.M)
            or not gas or not output or not timing):
        raise ValueError(f"{vm} failed to return a stable successful result:\n{report}")
    return dict(vm=vm, gas_used=int(gas[1]), output=output[1],
                mean_wall_ns=int(timing[1]), iterations=int(timing[2]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path, help="directory containing binary contract and calldata")
    parser.add_argument("--evmc", default="evmc", help="path to the EVMC 12.1 CLI")
    parser.add_argument("--vm", required=True, help="EVMC plugin to benchmark")
    parser.add_argument("--reference", required=True, help="reference EVMC plugin")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        code, data = (Path(temp) / name for name in ("contract", "calldata"))
        for path in (code, data):
            path.write_text((args.case / path.name).read_bytes().hex())
        reference = run(args.evmc, args.reference, code, data)
        result = run(args.evmc, args.vm, code, data)
    for field in ("gas_used", "output"):
        if reference[field] != result[field]:
            raise ValueError(f"{args.case.name}: different {field}: {reference[field]} and {result[field]}")
    print(json.dumps(dict(case=args.case.name, revision="Cancun", gas_limit=150000000,
                          reference=reference, candidate=result)))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
