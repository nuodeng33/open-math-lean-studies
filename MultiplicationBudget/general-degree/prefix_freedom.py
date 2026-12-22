"""Lower bounds on prefix-space dimension. No enumeration of real coefficients."""

import bellman

# (budget, degree floor, dimension that must be reached at the fourth cut).
# The floors are already above the previous algebraic maximum.
CASES = (
    (6, 30, 6),
    (6, 32, 9),
    (7, 42, 5),
    (7, 44, 9),
    (8, 55, 5),
    (8, 56, 5),
    (9, 70, 5),
    (9, 72, 6),
    (10, 85, 4),
    (10, 88, 6),
    (11, 108, 6),
    (12, 128, 4),
)
PREVIOUS = {6: 20, 7: 32, 8: 44, 9: 56, 10: 72, 11: 88, 12: 108}


def exclude(m, floor, height, cut=4):
    """Exclude all degrees at least floor when the cut space has dimension budget height."""
    if floor <= PREVIOUS[m] or cut >= m:
        raise ValueError("need a genuine last gate and a cut before it")
    limit = m * m + 1 - floor
    table = {(1,): 0}
    visits = 0
    stack = []
    for i in range(m):
        visits += len(table)
        new = {}
        if i == cut:
            table = {D: max(loss, i * (i - 1) - height) for D, loss in table.items()}
        stack.append({D: (loss, ()) for D, loss in table.items()})
        for degrees, loss in table.items():
            if not bellman.room(degrees, loss, m, floor):
                continue
            # Leave the final pivot free. Check even the old pivots as possible outputs.
            last = i == m - 1
            for a, b, z, cost in bellman.children(
                degrees, loss, limit, stop=floor if last else None
            ):
                after = tuple(sorted((*degrees, z), reverse=True))
                if last:
                    for j, r in enumerate(after):
                        if r >= max(floor, z) and r + cost + j <= m * m + 1:
                            remaining = m * m + 1 - r - j - (cost - loss)
                            if bellman.reverse(
                                degrees, a, b, z, r, stack, remaining, m
                            ):
                                raise AssertionError((m, floor, height, after, r, cost))
                elif cost < new.get(after, limit + 1):
                    new[after] = cost
        table = new
    return visits


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("products floor dimension>= visited (basic and jump pruning)")
    for budget, degree, bound in CASES:
        counts = []
        for jump in False, True:
            bellman.JUMP = jump
            counts.append(exclude(budget, degree, bound - 1))
        print(budget, degree, bound, *counts)
