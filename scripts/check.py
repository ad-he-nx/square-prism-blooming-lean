"""Verify the submitted files and pinned dependencies with Python 3.11 or later."""
import json
from hashlib import sha256
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    def read(path):
        return (ROOT / path).read_text(encoding="utf-8")

    records = read("provenance/SHA256SUMS").splitlines()
    for entry in records:
        digest, name = entry.split("  ", 1)
        path = ROOT / name
        require(not path.is_symlink() and path.is_file(), f"Missing regular file {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        if path.suffix == ".lean":
            text = read(name)
            require(re.search(r"^module\s*$", text, re.M), f"Missing module header in {name}")
            require(len(text.splitlines()) <= 10000, f"Too many lines in {name}")
    cfg = json.loads(read("comparator.json"))
    require(set(cfg["permitted_axioms"]) == ALLOWED, "Check the axiom policy")
    names = cfg["theorem_names"]
    require(names and len(set(names)) == len(names), "Missing or duplicate targets")
    ch = read(cfg["challenge_module"] + ".lean")
    sol = read(cfg["solution_module"] + ".lean")
    require(len(ch.splitlines()) <= 1000 and len(ch.encode()) <= 102400, "Challenge too large")
    imports = re.findall(r"^(?:public )?import (\S+)", ch, re.M)
    require(imports and all(m.startswith(("Mathlib.", "Lean.", "Init.", "Std.")) or
            m in ("Mathlib", "Lean", "Init", "Std") for m in imports), "Check Challenge imports")
    require(not re.search(r"^(?:public )?import Challenge\b", sol, re.M), "Check Solution imports")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.37.1", "Check toolchain")
    pins = {d["name"]: d["rev"] for d in json.loads(read("lake-manifest.json"))["packages"]}
    require(all(re.fullmatch(r"[a-f0-9]{40}", rev) for rev in pins.values()), "Unpinned package")
    for d in tomllib.loads(read("lakefile.toml")).get("require", []):
        require(pins.get(d["name"]) == d["rev"], "Lake dependency mismatch")
    print(f"Checked {len(records)} files, {len(pins)} dependency pins and {len(names)} target names.")


if __name__ == "__main__":
    main()
