"""Read the kernel's transitive axiom report for every comparison target."""
import json
import re
import subprocess
import tempfile
from pathlib import Path

from check import ROOT, ALLOWED, main as check_sources


def main():
    check_sources()
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "Audit.lean"
        source.write_text(
            "import " + config["solution_module"] + "\n" +
            "".join("#print axioms " + n + "\n" for n in config["theorem_names"]),
            encoding="utf-8",
        )
        run = subprocess.run(
            ["lake", "env", "lean", "--trust=0", str(source)],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    print(run.stdout, end="")
    run.check_returncode()
    for name in config["theorem_names"]:
        report = re.search(
            r"(?m)^'" + re.escape(name) +
            r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
            run.stdout,
        )
        if report is None:
            raise SystemExit(f"Missing axiom report for {name}")
        used = {s.strip() for s in (report.group(1) or "").split(",") if s.strip()}
        if used - ALLOWED:
            raise SystemExit(f"Unexpected dependencies for {name}: {sorted(used - ALLOWED)}")
    print("All selected proofs use only permitted axioms.")


if __name__ == "__main__":
    main()
