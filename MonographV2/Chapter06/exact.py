"""An independent integer check of the 32 real rank certificates.

Read the literal Lean expressions as an arithmetic graph. Check each
degree by polynomial convolution. At each of 57 sample points, accumulate
exact reverse derivatives. Packed certificates must satisfy the full
integer identity. This extra check has no role in the Lean proofs.
"""
from __future__ import annotations

import ast
from itertools import zip_longest
import re

N = 57


def check(condition, label):
    if not condition:
        raise ValueError(label)


def arithmetic(text):
    nodes, names = [], {}

    def node(key, a, b):
        nodes.append((key, a, b))
        return len(nodes) - 1

    names["x"] = node("x", 0, None)
    names["one"] = node("leaf", 1, None)
    keys = re.findall(r"^  \| (\d+), (\d+), (\d+) => \((-?\d+),\s*(some \d+|none)\)$", text, re.M)
    check(len(keys) > 30 and "| _,_,_ => (0,none)" in text, "key table")
    slots = set()
    for a, b, c, value, param in keys:
        i = None if param == "none" else int(param.split()[1])
        key = f"k_{a}_{b}_{c}"
        check(key not in names, key)
        if i is not None:
            slots.add(i)
        names[key] = node("leaf", int(value), i)
    check(slots == set(range(N)), "coordinate set")

    def visit(e):
        if isinstance(e, ast.Name):
            if e.id not in names and re.fullmatch(r"k_\d+_\d+_\d+", e.id):
                names[e.id] = node("leaf", 0, None)
            return names[e.id]
        check(isinstance(e, ast.BinOp) and isinstance(e.op, (ast.Add, ast.Sub, ast.Mult)), "operator")
        return node(type(e.op), visit(e.left), visit(e.right))

    for label, expr in re.findall(r"^def (t_\w+) : Term 57 := (.+)$", text, re.M):
        check(label not in names, label)
        expr = re.sub(r"entry \(key (\d+) (\d+) (\d+)\)", r"k_\1_\2_\3", expr)
        expr = expr.replace(".lit (1 : ℤ)", "one").replace("Term.x", "x")
        names[label] = visit(ast.parse(expr, mode="eval").body)
    return nodes, names


def degrees(nodes, names, guard):
    coeffs = []
    for op, a, b in nodes:
        if op == "x":
            v = [0, 1]
        elif op == "leaf":
            v = [a]
        elif op is ast.Mult:
            v = [0] * (len(coeffs[a]) + len(coeffs[b]) - 1)
            for i, u in enumerate(coeffs[a]):
                for j, w in enumerate(coeffs[b]):
                    v[i + j] += u * w
        else:
            sign = 1 if op is ast.Add else -1
            v = [u + sign * w for u, w in zip_longest(coeffs[a], coeffs[b], fillvalue=0)]
        while len(v) > 1 and v[-1] == 0:
            v.pop()
        coeffs.append(v)
    labels = re.findall(r"^theorem guard_(\w+) : .*natDegree = (\d+)\}", guard, re.M)
    check(len(labels) == 9 and labels[-1] == ("output", "56"), "nine guards")
    for name, d in labels:
        p = coeffs[names["t_" + name]]
        check(len(p) == int(d) + 1 and p[-1] % 101 != 0, "pivot " + name)
    return [int(d) for _, d in labels]


def gradient(nodes, target, x):
    values = []
    for op, a, b in nodes:
        if op == "x":
            z = x
        elif op == "leaf":
            z = a
        elif op is ast.Add:
            z = values[a] + values[b]
        elif op is ast.Sub:
            z = values[a] - values[b]
        else:
            z = values[a] * values[b]
        values.append(z)
    d = [0] * len(nodes)
    d[target] = 1
    row = [0] * N
    for i in reversed(range(len(nodes))):
        op, a, b = nodes[i]
        if op == "leaf":
            if b is not None:
                row[b] += d[i]
        elif op is ast.Mult:
            d[a] += d[i] * values[b]
            d[b] += d[i] * values[a]
        elif op in (ast.Add, ast.Sub):
            d[a] += d[i]
            d[b] += d[i] if op is ast.Add else -d[i]
    return row


def bound(nodes, target):
    accum = []
    for op, a, b in nodes:
        if op == "leaf":
            r = abs(a), 127 if b is not None else 0
        elif op == "x":
            r = 56, 0
        else:
            v, u = accum[a]
            w, t = accum[b]
            r = (v * w, v * t + u * w) if op is ast.Mult else (v + w, u + t)
        accum.append(r)
    return accum[target][1]


def decode(s, name, width, subtract=0):
    body = re.search(r"^def " + name + r" [^\n]*:= #?\[([^]]*)\]", s, re.M)[1]
    values = [int(n, 0) for n in re.findall(r"0x[0-9a-f]+|[0-9]+", body)]
    check(len(values) == N and all(0 <= v < 1 << (N * width) for v in values), name)
    mask = (1 << width) - 1
    return [[((v >> (width * j)) & mask) - subtract for j in range(N)] for v in values]


def literal(text, name):
    s = text.split("def " + name + "Nat : List (List ℕ) := ")[1].split("def " + name + "Mat")[0]
    rows = ast.literal_eval(s.strip())
    check(len(rows) == N and all(len(row) == N and all(type(a) is int and a >= 0 for a in row)
                                  for row in rows), name)
    return rows


def rank(data, tag):
    nodes, names = arithmetic(data["Rank" + tag].decode())
    pivots = degrees(nodes, names, data["Guard" + tag].decode())
    target = names["t_output"]
    jac = [gradient(nodes, target, x) for x in range(N)]
    quotient = None
    if "Cert" + tag in data:
        text = data["Cert" + tag].decode()
        width = int(re.search(r"def width : ℕ := (\d+)", text)[1])
        check(1 <= width <= 4096 and bound(nodes, target) <= 1 << width, "carry bound " + tag)
        inverse = decode(text, "rawInverseL", 7)
        quotient = decode(text, "quotientDataL", width + 1, 1 << width)
    else:
        text = data["Matrices" + tag].decode()
        if "List (List ℕ)" in text:
            matrix, inverse = literal(text, "m"), literal(text, "r")
        else:
            matrix = decode(text, "mNat", 7)
            inverse = list(zip(*decode(text, "rNat", 7), strict=True))
        check(all((x - y) % 101 == 0 for a, b in zip(jac, matrix, strict=True)
                  for x, y in zip(a, b, strict=True)), "sample matrix " + tag)
    cols = list(zip(*inverse, strict=True))
    for i, row in enumerate(jac):
        for j, col in enumerate(cols):
            diff = sum(x * y for x, y in zip(row, col, strict=True)) - int(i == j)
            if quotient is None:
                check(diff % 101 == 0, "inverse " + tag)
            else:
                check(diff == 101 * quotient[i][j], "integer identity " + tag)
    return pivots
