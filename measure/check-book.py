"""Validate book/manual structure and selected numerical arguments with exact fractions."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import re


def read(stem):
    return Path(__file__).with_name(stem + ".tex").read_text()


def structure():
    chapters = re.findall(r"\\input\{(ch\d\d-[^}]+)\}", read("measure"))
    manual = re.findall(r"(?m)^\\chapterproblems\{(.+?)\}\{(.+?)\}", read("solutions"))
    assert len(chapters) == len(manual) == 19
    total = proofs = 0
    for i, (stem, (name, problems)) in enumerate(zip(chapters, manual), 1):
        prefix = f"ch{i:02d}-"
        assert stem.startswith(prefix) and problems == prefix + "problems", stem
        assert r"\chapter{" + name + "}" in read(stem), stem
        assert read(stem).count(r"\input{" + problems + "}") == 1, stem
        body = read(problems)
        blocks = re.findall(r"\\begin\{(problem|solution)\}(.*?)\\end\{\1\}", body, re.S)
        assert len(blocks) == len(re.findall(r"\\begin\{(?:problem|solution)\}", body))
        assert blocks and [k for k, _ in blocks] == ["problem", "solution"]*(len(blocks)//2), stem
        assert all(s.strip() for _, s in blocks), stem
        total += len(blocks)//2
        proofs += body.count(r"\begin{fullproof}")
    print(f"19 matching chapters, {total} problem/solution pairs, {proofs} full proof boxes.")


def rows(stem, columns, indices):
    data = []
    chapter = read(stem)
    if stem == "ch12-growth":
        chapter = chapter.split(r"\bottomrule", 1)[0]
    for line in chapter.splitlines():
        cells = re.findall(r"\$([0-9.]+)\$", line)
        if " & " in line and len(cells) == columns and line.startswith("$"):
            data.append((int(cells[0]), *cells[1:]))
    assert [r[0] for r in data] == indices, data
    return data


def rounded(value, printed):
    places = len(printed.partition(".")[2])
    assert abs(value-Q(printed)) <= Q(1, 2*10**places), printed


def tables():
    for n, lo, hi in rows("ch12-growth", 3, [1, 2, 4, 12, 52, 365, 8760]):
        rounded(Q(n+1,n)**n, lo)
        rounded(Q(n+1,n)**(n+1), hi)
    for n, partial, lo, hi in rows("ch13-sums", 4, [5, 10, 100, 1000]):
        s = sum(Q(1,j*j) for j in range(1,n+1))
        rounded(s, partial)
        assert Q(lo) <= s+Q(1,n+1) < s+Q(1,n) <= Q(hi), n
    for n, lo, hi in rows("ch13-sums", 3, [4, 10, 20]):
        s = sum(Q((-1)**(j+1), j) for j in range(1,n+1))
        assert Q(lo) <= s < s+Q(1,n+1) <= Q(hi), n
    print("7 compound interest and 7 series rows checked.")


def calculus():
    # The maxima are printed as truncated decimal prefixes.
    maxima = re.findall(r"(?m)^\$(\d+)\$ & \$(0\.\d+)\\ldots\$ & \$(0\.\d+)\\ldots\$",
                        read("ch15-calculus"))
    assert [int(n) for n, _, _ in maxima] == [16, 64]
    for count, lo, hi in maxima:
        n = int(count)
        best = max(Q(i,n) - Q(i,n)**3 for i in range(n+1))
        for printed, exact in [(lo, best), (hi, best+Q(1,n))]:
            assert Q(printed) <= exact < Q(printed)+Q(1,10**len(printed.split(".")[1]))
    for n, lo, hi, gap in rows("ch16-derivatives", 4, [4, 16, 64]):
        lower = sum(Q(n, n*n+i*i) for i in range(1,n+1))
        assert Q(gap) == Q(1,2*n)
        assert Q(lo) <= lower < lower+Q(gap) <= Q(hi)
    for n, lo, hi, width in rows("ch18-odes", 4, [4, 10, 100, 1000]):
        a, b = Q(n+1,n)**n, Q(n,n-1)**n
        assert Q(lo) <= a < b <= Q(hi)
        rounded(b-a, width)

    # Integrate the two polynomial edges term by term, with constant term 1.
    def step(coeffs):
        return [Q(1)] + [c/j for j,c in enumerate(coeffs, 1)]

    def evaluate(coeffs, t):
        return sum(c*t**j for j,c in enumerate(coeffs))

    source = read("ch18-odes")
    tubes = re.findall(r"(?m)^\$(\d+)\$ & \$\\ival\{([\d.]+)\}\{([\d.]+)\}\$ & \$([\d.]+)\$", source)
    assert [int(n) for n, *_ in tubes] == list(range(5))
    a, b = [Q(1)], [Q(2)]
    for n, lo, hi, gap in tubes:
        left, right = evaluate(a, Q(1,2)), evaluate(b, Q(1,2))
        assert Q(lo) <= left < right <= Q(hi)
        rounded(right-left, gap)
        a, b = step(a), step(b)

    a, b = [Q(1)], [Q(1), Q(2)]
    for n in range(11):
        assert a == [Q(1,factorial(j)) for j in range(n+1)]
        assert b == a + [Q(2,factorial(n+1))]
        if n == 4:
            lo, hi = evaluate(a, 1), evaluate(b, 1)
            assert rf"\ival{{{lo}}}{{{hi}}}" in source
        if n in (8, 9):
            assert (evaluate(b,1)-evaluate(a,1) < Q(1,10**6)) == (n == 9)
        a, b = step(a), step(b)
    print("Extrema, rectangle sums, Euler bounds and both Picard tubes checked.")


def cases():
    candidates = [(isqrt(2*q*q), q) for q in range(1,101)]
    a = max(Q(p,q) for p,q in candidates)
    b = min(Q(p+1,q) for p,q in candidates)
    assert a == Q(140,99) and b == Q(99,70) and ((a+b)/2)**2 > 2
    assert r"140\times99" in read("ch05-problems")
    for x, k, lo, hi, chapter in [
            (Q(1,20), 3, "1.0512708", "1.0512711", "ch12-growth"),
            (Q(1,10), 5, "1.105170916", "1.105170919", "ch12-problems"),
            (Q(1,2), 5, "1.648697", "1.648722", "ch12-problems")]:
        s = sum(x**j/factorial(j) for j in range(k+1))
        bound = x**(k+1)/factorial(k+1)/(1-x/(k+2))
        assert Q(lo) <= s < s+bound <= Q(hi)
        assert r"\ival{" + lo + "}{" + hi + "}" in read(chapter)
    for annual in ["5.99999", "6.00001"]:
        i = Q(annual)/1200
        assert Q("386.6559") < 20000*i/(1-(1+i)**-60) < Q("386.6562")
        assert annual in read("ch14-problems")
    polynomial = read("ch19-polynomials")
    for lo, hi in [("0.337666765","0.337666766"), ("1.307486100","1.307486101")]:
        a, b = Q(lo), Q(hi)
        assert (a**4-3*a+1)*(b**4-3*b+1) < 0 and lo in polynomial and hi in polynomial
    x = Q("2.094551")
    assert x*x-2 == Q("2.387143891601") and "2.387143891601" in polynomial
    assert x**3-2*x-5 == Q("-0.000005374703233849") and "0.000005374703233849" in polynomial
    print("Screen optimum, exponential tails, loan rounding, quartic brackets and cubic residual checked.")


def integral():
    # Recompute the Appendix B heights as fractions independently of its integer formula.
    n = 4096
    total = 0
    for j in range(n):
        x = 3 + Q(2*j+1, 2*n)
        total += 10**10 // (x**3-2*x-5)
    text = read("appB-partial-fractions")
    assert str(total) in text and f"n={n}" in text
    lo, hi = re.search(r"(0\.035\d+) < \\int_3\^4 .* < (0\.035\d+)", text).groups()
    mean = Q(total, n*10**10)
    error = Q(1, 12*n*n)
    assert Q("0.03511305") < Q(lo) < mean-error
    assert mean+error+Q(1, 10**10) < Q(hi) < Q("0.03511315")
    print(f"Appendix B midpoint sum and rounding cell verified using {n} rational heights.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled")
    structure()
    tables()
    calculus()
    cases()
    integral()
