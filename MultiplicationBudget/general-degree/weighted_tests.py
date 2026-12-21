"""Small integer checks for WEIGHTED-LIFTS.md. No external packages."""


def degree_relaxation():
    # Positive pivots only. A redundant product can always be skipped.
    states = {(1,)}
    counts = [1]
    for _ in range(6):
        new = set()
        for pivots in states:
            for i, a in enumerate(pivots):
                for b in pivots[: i + 1]:
                    top = a + b
                    candidates = range(2, top) if top in pivots else (top,)
                    for z in candidates:
                        if z not in pivots:
                            new.add(tuple(sorted(pivots + (z,))))
        states = new
        counts.append(len(states))
        if any(44 in pivots for pivots in states):
            raise ArithmeticError("degree 44 in a shorter history")
    if counts != [1, 1, 2, 6, 26, 153, 1192]:
        raise ArithmeticError(counts)
    print("positive pivot sets through six gates:", counts, "none with 44")


def height_rescaling():
    # Entry (d,e) for each factor gives formal degree d and height e.
    # Each factor is allowed to use all registers of formal degree <=d.
    factors = [
        ((1, 1), (1, 1)),
        ((2, 3), (2, 3)),
        ((4, 7), (4, 7)),
        ((8, 15), (4, 7)),
        ((12, 23), (12, 23)),
        ((12, 23), (12, 23)),
        ((24, 47), (24, 47)),
    ]
    registers = [(0, 0), (1, 0)]
    edges = 0
    for pair in factors:
        for d, e in pair:
            for D, h in registers:
                if D <= d:
                    if 4 * (e - h - 1) > 95 * (d - D):
                        raise ArithmeticError("input edge exceeds cap")
                    edges += 1
        registers.append(tuple(sum(c) for c in zip(*pair)))
    for D, h in registers:
        if 4 * (-h - 1) > 95 * (44 - D):
            raise ArithmeticError("readout edge exceeds cap")
        edges += 1
    if registers[-1] != (48, 94):
        raise ArithmeticError(registers)
    print("formal (degree,height):", registers[2:], "edges checked:", edges)


if __name__ == "__main__":
    degree_relaxation()
    height_rescaling()
