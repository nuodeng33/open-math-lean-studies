"""Exact hinge/contact intersection at length four and window accounting checks."""
from collections import Counter
from itertools import product
from random import Random

from verify_o8_fixed_mask_cones import (
    all_points, bits, common, index_rays, masks, neg, pos, rays,
)
from verify_o8_fixed_mask_contacts import score


def hinge(a, b, f, p, q, full):
    # 0 no possible wrong exclusive, or the stronger row has an exclusive error.
    # 1 strict signs fail. 2 limiting face fails. 3 all necessary tests pass.
    bad = b & ~a & f
    wrong = a & ~f
    if wrong & ~b or not bad:
        return 0
    plus = (a, b, a & b & f)
    minus = (all_points ^ a, all_points ^ b, wrong)
    cone = common(q+p, plus+minus, full)
    for row, mask in zip(p+q, plus+minus):
        if any(not (cone & row[i]) for i in bits(mask)):
            return 1
    face = common([p[1]], [bad], cone)
    if not any(face & p[0][i] for i in bits(wrong)):
        return 2
    return 3


def enumerate_pairs():
    ms = masks()
    lines = rays()
    full = (1 << (2*len(lines)))-1
    ix = index_rays(lines)
    p, q = ix[:3], ix[3:]
    cases = {(a, b, s): (score(a, b, s, p, q, full), hinge(a, b, s, p, q, full))
             for a, b, s in product(ms, ms, (pos, neg))}
    counts = Counter()
    discordant = 0
    for a, b in product(ms, repeat=2):
        runs = [cases[i, j, s] for i, j in [(a, b), (b, a)] for s in (pos, neg)]
        contact = any(r > 1 for r, _ in runs)
        stage = max(h for _, h in runs)
        counts[contact, stage] += 1
        if contact and stage == 3 and not any(r > 1 and h == 3 for r, h in runs):
            discordant += 1
    print("lines, masks, pairs", len(lines), len(ms), sum(counts.values()))
    print("contact pass, hinge stage", sorted(counts.items()))
    print("survivors with no common orientation", discordant)
    assert len(lines) == 99903 and len(ms) == 133
    assert counts == {(False, 0): 4535, (False, 1): 2310, (False, 2): 3700,
                      (False, 3): 42, (True, 0): 2424, (True, 1): 1194,
                      (True, 2): 206, (True, 3): 3278}
    assert counts[True, 3] == 7102 - 3824


def windows():
    rng = Random(82725)
    trials = total = 0
    for _ in range(300):
        length = rng.randrange(1, 125)
        rad = rng.randrange(1, 29)
        eta = 1/rng.randrange(100, 10000)
        z = [rng.uniform(.1, 50.) for _ in range(length)]
        b = [rng.uniform(0., 1.) for _ in z]
        work = [u*v*rng.random() for u, v in zip(z, b)]
        d = [rng.uniform(0., 10.) for _ in z]
        centers = [k for k in range(length) if rng.random() < .6]
        budget = sum(d)
        n = 2*rad+1
        trial = 0.
        weighted = 0.
        local_sum = 0.
        for k in centers:
            win = range(max(0, k-rad), min(k+rad+1, length))
            norm = sum(d[t] for t in win)
            local_sum += norm
            trial += b[k]*norm**.5
            weighted += work[k]*norm**.5/z[k]
            assert eta*sum(d[t]**.5 for t in win) <= eta*(n*norm)**.5+1e-12
            total += 1
        assert local_sum <= n*budget+1e-8
        assert weighted <= trial+1e-9
        assert trial <= (sum(b[k]**2 for k in centers)*n*budget)**.5+1e-8
        trials += 1
    print("window families, centers", trials, total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    windows()
    enumerate_pairs()
