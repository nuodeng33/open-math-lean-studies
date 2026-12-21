"""Independent checks of width corrections by direct earlier-cut counts."""

import delayed_front as f


def direct(prefix, levels, split, widths):
    heights = [1] + [a + b for a, b in prefix]
    cuts = [(j, h) for j, h in enumerate(heights, 1)]
    loss = f.prefix_loss(prefix)
    for i, (kind, b) in enumerate(zip(levels, widths)):
        n, a = cuts[-1]
        h = a + cuts[-2][1] if kind == "S" else 2 * a - int(kind == "N")
        q = min(
            h - n,
            n * (n - 1) // 2 + 1,
            min(a + k + (n - j) * (n - j + 1) // 2 - n for j, k in cuts),
        )
        if q < b:
            return None
        old = 2 * (n - 1) - int(kind != "D")
        loss += b * (2 * (n - 1) + b - 1 + int(i >= split) - min(old, q - b))
        cuts.append((n + b, h))
    return loss


def allocations(total, levels):
    if not levels:
        if not total:
            yield ()
        return
    top = 2 if levels[1:2] == "N" else total - 2 * (len(levels) - 1)
    for b in range(2, top + 1):
        for suffix in allocations(total - b, levels[1:]):
            yield (b,) + suffix


if __name__ == "__main__":
    checked = 0
    for m in range(11, 16):
        for r, score, prefix, levels, widths, lag in f.plans(m):
            n, split = sum(widths), len(levels) - lag
            losses = [direct(prefix, levels, split, b) for b in allocations(n, levels)]
            if score != min(y for y in losses if y is not None):
                raise ArithmeticError((m, r, levels, score, losses))
            if direct(prefix, levels, split, widths) != score:
                raise ArithmeticError("recorded assignment")
            checked += 1
    print("corrected minima rechecked on", checked, "retained plans for 11 through 15")
    prefix = ((1, 1), (2, 2), (4, 1))
    losses = []
    for i in range(5):
        b = [2] * 5
        b[i] += 1
        score = direct(prefix, "DDDDD", 3, b)
        losses.append(score)
        print("degree 200 widths", b, "loss", score)
    if losses != [33, 29, 26, 27, 27]:
        raise ArithmeticError("width profile")
    print("PASS")
