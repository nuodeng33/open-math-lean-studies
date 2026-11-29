"""Check the emitted six-gate SMT syntax against the formal circuit, without an SMT solver."""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from global_query import sentence


def parse(text):
    """Read the emitter's S-expression fragment, including simultaneous let bindings."""
    stack = [[]]
    for token in re.findall(r"\(|\)|[^\s()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(token)
    assert len(stack) == 1
    return stack[0]


def monomials(expr):
    """Each coefficient of a row or product is a sum of one- or two-variable terms."""
    if expr == "0":
        return []
    if isinstance(expr, str):
        return [(expr,)]
    if expr[0] == "+":
        return [term for summand in expr[1:] for term in monomials(summand)]
    assert expr[0] == "*" and len(expr) == 3
    assert all(isinstance(symbol, str) for symbol in expr[1:])
    return [tuple(sorted(expr[1:]))]


def test_universal_query():
    logic, assertion, check = parse(sentence(6, 32))
    assert logic == ["set-logic", "NRA"] and check == ["check-sat"]
    y = [f"y{i}" for i in range(33)]
    assert assertion[0] == "assert"
    quantifier, center, outer = assertion[1]
    assert quantifier == "exists" and center == [[s, "Real"] for s in [*y, "radius"]]
    assert outer[:-1] == ["and", ["not", ["=", y[-1], "0"]], [">", "radius", "0"]]
    negation, inner = outer[-1]
    quantifier, parameters, body = inner
    assert negation == "not" and quantifier == "exists"

    stages = [([f"a{j}", f"b{j}"], j) for j in range(6)] + [(["out"], 6)]
    weights = [f"{row}w{i}" for rows, j in stages for row in rows for i in range(j + 2)]
    assert len(weights) == 62 and parameters == [[w, "Real"] for w in weights]

    def read_layer(expected):
        nonlocal body
        let, bindings, body = body
        assert let == "let" and len(bindings) == len(expected)
        actual = {key: sorted(monomials(expr)) for key, expr in bindings}
        assert actual == {key: sorted(terms) for key, terms in expected.items()}

    for rows, j in stages:
        # At stage j the inputs are 1, X, and products g0,...,g(j-1).
        cap = 2**j
        expected = {}
        for row in rows:
            for k in range(cap + 1):
                terms = [(f"{row}w{k}",)] if k < 2 else []
                for s in range(j):
                    if k <= 2 ** (s + 1):
                        terms.append(tuple(sorted((f"{row}w{s+2}", f"g{s}c{k}"))))
                expected[f"{row}c{k}"] = terms
        read_layer(expected)
        if j < 6:
            read_layer({
                f"g{j}c{k}": [(f"a{j}c{i}", f"b{j}c{k-i}")
                               for i in range(max(0, k-cap), min(k, cap)+1)]
                for k in range(2*cap+1)
            })

    exact_degree = [["not", ["=", "outc32", "0"]]]
    exact_degree.extend(["=", f"outc{k}", "0"] for k in range(33, 65))
    box = []
    for i in range(33):
        for a, b in ((y[i], f"outc{i}"), (f"outc{i}", y[i])):
            box.append(["<", ["-", a, b], "radius"])
    assert body == ["and", *exact_degree, *box]


if __name__ == "__main__":
    test_universal_query()
    print("Verified 62 weights, 13 simultaneous let layers, 65 output slots and the open-box quantifiers.")
