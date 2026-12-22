#!/usr/bin/env bash
# Compare all constants of the challenge file (types, values, proofs) with those of the project, with one
# environment for each process (7 GB). Only the main theorems, `sorry` in the challenge, may differ.
set -euo pipefail
cd "$(dirname "$0")/.."
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
dump() {
  until [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge 9 ]; do sleep 5; done
  systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 nice -n 19 \
    lake env lean --run scripts/DumpConstants.lean "$@"
}
dump EquivalentNormsChallenge > "$t/c"; dump EquivalentNormsSolution "$t/c" > "$t/s"
python3 - "$t" <<'P'
import json, sys
rd = lambda f: {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in open(f)}
c, s = rd(sys.argv[1] + "/c"), rd(sys.argv[1] + "/s")
main = set(json.load(open("comparator/challenge.json"))["theorems"])
bad = [n for n in c if n not in s or (c[n][:3] != s[n][:3] if n in main else c[n] != s[n])]
print(f"{len(c)} constants, {len(main & set(c))} main theorems, {len(bad)} different", *bad, sep="\n  ")
sys.exit(bool(bad) or not main <= set(c))
P
