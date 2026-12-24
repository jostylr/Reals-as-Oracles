"""Recheck the numerical statements printed in the book's text and solutions.

Every formula is cut at its relation signs. When two neighbouring sides are both
plain numbers (decimals, fractions, powers, roots, pi) the relation is tested:
  =, <, >, \\le, \\ge   exactly as stated, so a rounded value needs \\approx;
  \\approx              up to one unit in the last printed digit;
  \\ival{a}{b}          endpoint by endpoint.
Formulas followed by a question mark, and sides containing letters, are skipped, so a
clean run says that the arithmetic is right, not that the reasoning is.
"""
from decimal import Decimal as D, getcontext, InvalidOperation, DivisionByZero
from pathlib import Path
import re
import sys

getcontext().prec = 60
PI = D("3.14159265358979323846264338327950288419716939937510582097494")
HERE = Path(__file__).resolve().parent
TOKEN = re.compile(r"\\[a-zA-Z]+|\d+(?:\.\d+)?|\.\d+|\S")


class NotNumeric(Exception):
    pass


class Parser:
    """Arithmetic only. Raises NotNumeric at the first letter or unknown macro."""

    def __init__(self, text):
        text = text.replace("{,}", "").replace(r"\,", " ").replace(r"\;", " ")
        text = re.sub(r"\\(?:bigl|bigr|Bigl|Bigr|left|right)\b", "", text)
        self.toks, self.i = TOKEN.findall(text), 0

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, want=None):
        tok = self.peek()
        if tok is None or (want and tok != want):
            raise NotNumeric
        self.i += 1
        return tok

    def value(self):
        out = self.sum()
        if self.peek() is not None:
            raise NotNumeric
        return out

    def sum(self):
        out = self.product()
        while self.peek() in ("+", "-"):
            out = out + self.product() if self.take() == "+" else out - self.product()
        return out

    def product(self):
        if self.peek() == "-":
            self.take()
            return -self.product()
        out = self.power()
        while (tok := self.peek()) is not None:
            if tok in (r"\cdot", r"\times"):
                self.take()
                out *= self.power()
            elif tok == "/":
                self.take()
                out /= self.power()
            elif tok in ("(", r"\sqrt", r"\pi", r"\tfrac", r"\frac"):
                if tok in (r"\tfrac", r"\frac") and re.match(r"\d", self.toks[self.i - 1]):
                    raise NotNumeric   # a mixed number or a typo
                out *= self.power()
            else:
                break
        return out

    def power(self):
        out = self.atom()
        if self.peek() == "^":
            self.take()
            exponent = self.group()
            if exponent != int(exponent) and out <= 0:
                raise NotNumeric
            out = out ** (int(exponent) if exponent == int(exponent) else exponent)
        return out

    def group(self):
        if self.peek() == "{":
            self.take()
            out = self.sum()
            self.take("}")
            return out
        tok = self.take()
        if tok.isdigit():
            if len(tok) > 1:             # \tfrac23 and 2^10 take one digit
                self.i -= 1
                self.toks[self.i:self.i + 1] = [tok[0], tok[1:]]
                self.i += 1
            return D(tok[0])
        raise NotNumeric

    def atom(self):
        tok = self.take()
        if re.match(r"\.?\d", tok):
            return D(tok)
        if tok == "(":
            out = self.sum()
            self.take(")")
            return out
        if tok in (r"\tfrac", r"\frac", r"\dfrac"):
            top = self.group()
            return top / self.group()
        if tok == r"\sqrt":
            index = 2
            if self.peek() == "[":
                self.take()
                index = self.take()
                self.take("]")
                if not index.isdigit():
                    raise NotNumeric
            radicand = self.group()
            if radicand < 0:
                raise NotNumeric
            return radicand.sqrt() if int(index) == 2 else radicand ** (D(1) / int(index))
        if tok == r"\pi":
            return PI
        raise NotNumeric


def number(text):
    try:
        return Parser(text).value()
    except (NotNumeric, InvalidOperation, DivisionByZero):
        return None


def unit(text):
    """The last printed place of a decimal literal, or None if it is not one."""
    text = text.strip().replace("{,}", "")
    text, dots = re.subn(r"\s*\\(?:ldots|dots)$", "", text)
    match = re.fullmatch(r"-?\d+(?:\.(\d+))?(?:\s*\\times\s*10\^\{?(-?\d+)\}?)?", text)
    if not match:
        power = re.fullmatch(r"10\^\{-?\d+\.(\d+)\}", text)
        return number(text) * D(10).ln() / 10 ** len(power[1]) if power else None
    return D(10) ** (int(match[2] or 0) - len(match[1] or ""))


def braces(text, start):
    depth = 0
    for i in range(start, len(text)):
        depth += (text[i] == "{") - (text[i] == "}")
        if not depth:
            return text[start + 1:i], i + 1
    raise NotNumeric


def endpoints(text):
    """[a, b] for a lone \\ival{a}{b}, [a] for anything else."""
    text = text.strip()
    if not text.startswith(r"\ival{"):
        return [text]
    left, i = braces(text, len(r"\ival"))
    if text[i:i + 1] != "{":
        return [text]
    right, j = braces(text, i)
    return [left, right] if j == len(text) else [text]


def holds(left, relation, right):
    truncated = r"\ldots" in left + right or r"\dots" in left + right
    clean = [re.sub(r"\s*\\(?:ldots|dots)\s*$", "", side) for side in (left, right)]
    a, b = map(number, clean)
    if a is None or b is None:
        return None
    if relation in ("<", ">"):
        return a < b if relation == "<" else a > b
    slack = D(10) ** -40 * max(1, abs(a), abs(b))
    if relation in (r"\le", r"\ge"):
        return a <= b + slack if relation == r"\le" else a + slack >= b
    if relation == r"\approx" or truncated:
        return abs(a - b) <= max(unit(left) or 0, unit(right) or 0, slack)
    return abs(a - b) <= slack


def statements(source):
    source = re.sub(r"(?<!\\)%.*", "", source)
    for match in re.finditer(r"\\\[(.*?)\\\]|(?<!\\)\$(.+?)(?<!\\)\$", source, re.S):
        if source[match.end():match.end() + 1] == "?":
            continue
        formula = match[1] or match[2]
        parts = re.split(r"(=|<|>|\\le(?![a-z])|\\ge(?![a-z])|\\approx)", formula)
        line = source.count("\n", 0, match.start()) + 1
        for i in range(1, len(parts), 2):
            yield line, parts[i - 1], parts[i], parts[i + 1]


def main(paths):
    checked, wrong = 0, []
    for path in paths:
        for line, left, relation, right in statements(path.read_text()):
            right = right.strip().rstrip(".,;")
            ends = endpoints(left), endpoints(right)
            if len(ends[0]) != len(ends[1]):
                continue
            for a, b in zip(*ends):
                verdict = holds(a, relation, b)
                if verdict is not None:
                    checked += 1
                    if not verdict:
                        wrong.append(f"{path.name}:{line}: {a.strip()} {relation} {b.strip()}")
    for line in wrong:
        print(line)
    print(f"{checked} numerical statements checked, {len(wrong)} fail.")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main([Path(p) for p in sys.argv[1:]] or sorted(HERE.glob("*.tex"))))
