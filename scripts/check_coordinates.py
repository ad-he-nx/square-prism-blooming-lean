"""Compare the source of Table 1 with the integer data in Lean, exactly."""
from fractions import Fraction
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
tex = (base / "paper.tex").read_text(encoding="utf-8")
lean = (base / "Prism/Cuts.lean").read_text(encoding="utf-8")
grid = 10**18
units = {"S": Fraction(1, 10**5), "a": Fraction(1, 10**10)}

def parse(expr):
    expr = expr.strip()
    for symbol in ("+", "-"):
        if symbol in expr:
            left, right = expr.split(symbol, 1)
            return parse(left) + (1 if symbol == "+" else -1) * parse(right)
    for symbol, scale in units.items():
        if expr.endswith(symbol):
            return Fraction(expr[:-1] or "1") * scale
    return Fraction(expr)

table = tex.split(r"\begin{tabular}{@{}rlllll@{}}")[1].split(r"\end{tabular}")[0]
rows = [line.split("&") for line in table.splitlines() if re.match(r"^\d+ &", line)]
if [int(row[0]) for row in rows] != list(range(1, 21)):
    raise ValueError("Unexpected table row indices")
cols = ["".join(row[j] for row in rows) for j in range(1, 6)]
for name, data, size in [
        ("upper0", cols[0]+cols[1], 40), ("front", cols[2], 19),
        ("lower0", cols[3], 14), ("lower3", cols[4], 14)]:
    actual = [(parse(x)*grid, parse(y)*grid)
              for x, y in re.findall(r"\(([^,()]+),([^,()]+)\)", data)]
    src = lean.split("def " + name + " : Polygon := [")[1].split("]")[0]
    expected = [(int(x), int(y)) for x, y in re.findall(r"\((\d+), (\d+)\)", src)]
    if len(actual) != size or actual != expected:
        raise ValueError("Coordinate mismatch for " + name)
    print(f"{name} matches exactly ({size} pairs)")
