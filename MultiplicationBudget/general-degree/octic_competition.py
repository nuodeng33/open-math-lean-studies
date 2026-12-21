"""Two octic centers controlling the real lifts of conormal data from degree 32."""

from dyadic_chart import UNIT, refine, verify
from seven_cubic import chart, power

SEEDS = [
    [
        9395416010710726,
        -5417210104397895,
        -7046562008033045,
        4062907578298422,
        2491181795838258,
        -6680223709457013,
        1752951018579574,
        4410761199727995,
        16761433570189450,
        -8118166318559199,
        6871992923667449,
        1431590938671040,
        -1782461202359885,
        5380757705987577,
        2666535801174148,
        12716111023453262,
        6648093905613764,
        4105845304917840,
        8659364239880238,
        9919919566657724,
        -3406196244634942,
        4043048166195188,
        2785074060404511,
        46599196921700430,
        -22680403307468050,
        -8074469344133901,
        18139742713197020,
        -51162889753405,
        10814455334368062,
        -21616339843761976,
        14765999417493880,
        -2937171927689940,
        -1212756786216254,
        3048416285389911,
        6234816039760878,
        10108200794120244,
        -14040851109337694,
        -7113718238314034,
        22544168236033236,
        1394410679890717,
        19897227152646276,
        -43196688642894390,
        20732719930159868,
    ],
    [
        8071328404300991,
        -2596840461229830,
        -6053496303225744,
        1947630345922372,
        1750456106626144,
        -2750993723121316,
        751185855463886,
        74475811759624,
        21400906999044696,
        -5409382456837275,
        1099179718015038,
        13161568981654814,
        -1698099659034281,
        2776286465102876,
        6553193745951951,
        18256043319826640,
        648224544971666,
        -2765162193187211,
        13009544301331926,
        8042421036799964,
        -2891500134223442,
        -356417324643729,
        9495612958848900,
        39698842328661840,
        -37723252250048920,
        1091052764441932,
        6230654527136166,
        467586941121482,
        -4680170093153741,
        2870274672395996,
        -10157910432355620,
        -1043845418671879,
        563119150717653,
        4128546236064131,
        -1786990375371537,
        -8000418347927309,
        10591481003931856,
        15609370393529658,
        -18525739314829620,
        -5243244481559921,
        7173618411828223,
        -11073715190922406,
        10758731538393576,
    ],
]


def run(sign, seed):
    shift = power(3) - power(8) if sign == 1 else power(3) + power(8)

    def ev(z):
        return chart(z) + shift

    center = refine(ev, [x * UNIT // 10**16 for x in seed], 4)
    assert center[23] - (UNIT >> 40) > 3 * UNIT
    assert center[2] + (UNIT >> 40) < -UNIT // 2
    print("sign", sign, "kappa > 3 and H6 < -1/2")
    verify(ev, center, 40, 17, 145, 2)


def reverse(sign, seed):
    from flint import arb, arb_mat, ctx

    from seven_cubic_reverse import evaluate

    ctx.prec = 256

    def direct(z):
        f, J = evaluate(z)
        f[8, 0] -= sign
        f[3, 0] += 1
        return f, J

    x = [arb(t) / (10**16) for t in seed]
    for _ in range(5):
        f, J = direct(x)
        a = J.solve(f)
        x = [(t - a[j, 0]).mid() for j, t in enumerate(x)]
    f, J = direct(x)
    C = J.inv()
    box = [t + arb(0, arb(2) ** -64) for t in x]
    assert box[23] > 3 and box[2] < -arb(1) / 2
    d = direct(box)[1]
    q = arb_mat([[int(i == j) for j in range(43)] for i in range(43)]) - C * d
    assert max(sum(abs(t) for t in row).upper() for row in q.tolist()) < arb(2) ** -18
    assert max(abs(t[0]).upper() for t in (C * f).tolist()) < arb(2) ** -145
    print(
        "sign",
        sign,
        "reverse real products, ball radius 2^-64, defect < 2^-18, error < 2^-145",
    )


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("enable assertions")
    for sign, seed in zip((1, -1), SEEDS, strict=True):
        run(sign, seed)
        if "--reverse" in sys.argv:
            reverse(sign, seed)
    print("PASS")
