"""Replay the book's RatCalc examples and check outward rounding in its tables."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def examples():
    for path in sorted(HERE.glob("ch*.tex")):
        if path.name.endswith("-problems.tex"):
            continue
        block, = re.findall(r"\\begin\{rix\}(.*?)\\end\{rix\}", path.read_text(), re.S)
        for line in block.strip().split(r"\\"):
            entry, result = line.strip().split(" & ")
            for name, literal in [(r"\textasciigrave{}", "`"), (r"\textasciitilde{}", "~"),
                                  (r"\textasciicircum{}", "^"), (r"\#", "#")]:
                entry = entry.replace(name, literal)
            # Only send arithmetic expressions, never JavaScript from arbitrary prose.
            assert re.fullmatch(r"R`[0-9 #.+*:/^~()\-]+`", entry), entry
            yield path.name, entry, result


def replay(calc):
    rows = list(examples())
    data = "".join(entry + "\n" for _, entry, _ in rows)
    actual = subprocess.run(["bun", str(calc)], text=True, input=data,
                            stdout=subprocess.PIPE, check=True).stdout.splitlines()
    assert len(rows) == len(actual) and len({r[0] for r in rows}) == 15
    for (path, entry, want), got in zip(rows, actual):
        # The calculator can append a decimal display or an enclosure.
        exact = got.split(" = ")[0].split(" ⊆ ")[0]
        assert list(map(Q, exact.split(":"))) == list(map(Q, want.split(":"))), (
            path, entry, want, got)
    print(f"{len(rows)} exact examples across 15 chapters agree with RatCalc.")


def root_bounds(q):
    scale = 10**16
    n = isqrt(q.numerator * scale**2 // q.denominator)
    return Q(n, scale), Q(n + 1, scale)


def rows_of_table(name, heading):
    source = (HERE / name).read_text().split(heading, 1)[1].split(r"\bottomrule", 1)[0]
    for line in source.splitlines():
        if line.startswith("$") and " & " in line:
            yield tuple(map(Q, re.findall(r"\$([0-9.]+)\$", line)))


def check_tables():
    outer = root_bounds(Q(12))
    inner = (Q(3), Q(3))
    polygons = list(rows_of_table("ch11-geometry.tex", "sides $n$ & lower bound"))
    assert [row[0] for row in polygons] == [6, 12, 24, 48, 96]
    for n, lo, hi, width in polygons:
        assert lo <= inner[0] and outer[1] <= hi and hi-lo == width, n
        outer = tuple(2*a*b/(a+b) for a, b in zip(outer, inner))
        inner = tuple(root_bounds(a*b)[i] for i, (a, b) in enumerate(zip(outer, inner)))
    series = list(rows_of_table("ch12-growth.tex", "$k$ & lower bound"))
    assert [row[0] for row in series] == [4, 6, 8, 10]
    for k, lo, hi in series:
        k = int(k)
        partial = sum(Q(1, factorial(i)) for i in range(k+1))
        assert lo <= partial and partial + Q(1, k*factorial(k)) <= hi, k
    print("All nine polygon and factorial rows enclose their exact bounds.")


if __name__ == "__main__":
    check_tables()
    replay(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[1]/"apps/calc/index.js")
