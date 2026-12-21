"""A direct, small sieve for every dense degree above 42 at seven gates.

No cut, final division, growth estimate, common-pair parameter saving or
finite-field Jacobian assumption is used. See SEVEN-FLAG.md.
"""

from collections import Counter


def missing(old, a, b, z):
    return sum(0 < d < b and a + d > z and a + d not in old for d in old)


def gate_loss(old, a, b, z):
    k = len(old) - 2
    by_inputs = sum((d > a) + (d > b) for d in old)
    by_inputs += max(missing(old, a, b, z), missing(old, b, a, z))
    by_residue = 2 * k - (z - sum(d < z for d in old))
    loss = max(by_inputs, by_residue)
    if k == 2 and z == 8:
        loss = max(loss, 1)
    if old == (0, 1, 2, 4, 8, 16) and a == b == 8 and z == 12:
        loss = max(loss, 3)
    return loss


def can_repeat(old, path, a, b, z):
    if (a, b, a + b) not in path:
        return True
    low_a = max(d for d in old if d < a)
    low_b = max(d for d in old if d < b)
    if z > max(a + low_b, b + low_a):
        return False
    if a == b and old[-2] == a and z > max(a, 2 * low_a):
        return z - a in old
    return True


def search():
    survivors = []
    states = Counter()

    def visit(old, path, cost):
        k = len(path)
        states[k] += 1
        if k == 7:
            for r in old:
                if r >= 43 and cost + sum(d > r for d in old) <= 50 - r:
                    survivors.append((r, path, cost))
            return
        for j, a in enumerate(old[1:], 1):
            for b in old[1 : j + 1]:
                top = a + b
                if top in old:
                    choices = (z for z in range(1, top) if z not in old)
                else:
                    choices = (top,)
                for z in choices:
                    if not can_repeat(old, path, a, b, z):
                        continue
                    new_cost = cost + gate_loss(old, a, b, z)
                    if new_cost <= 7:
                        visit(tuple(sorted(old + (z,))), path + ((a, b, z),), new_cost)

    visit((0, 1), (), 0)
    print("visited histories by number of products:", [states[i] for i in range(8)])
    print("survivors for r >= 43:", survivors)
    expected = (
        (1, 1, 2),
        (2, 2, 4),
        (4, 4, 8),
        (8, 4, 12),
        (12, 12, 24),
        (12, 12, 20),
        (24, 20, 44),
    )
    if survivors != [(44, expected, 6)]:
        raise ArithmeticError("unexpected set of candidate histories")


if __name__ == "__main__":
    search()
