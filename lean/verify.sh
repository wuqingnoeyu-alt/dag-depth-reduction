#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LC_ALL=C.UTF-8
lake build
audit="$(lake env lean DagDepth/AxiomCheck.lean)"
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
import re, sys
from pathlib import Path
audit = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
checks = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", audit, re.M)
required = {"DagDepth.exists_depth_reduction_11_32",
            "DagDepth.exists_depth_reduction_175_512"}
assert required <= {name for name,_ in checks}, audit
for name, raw in checks:
    assert set(filter(None, map(str.strip, raw.split(",")))) <= allowed, (name, raw)
for p in Path("DagDepth").glob("*.lean"):
    src = p.read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b",src), p
print("Axiom and source audit passed.")
PY
