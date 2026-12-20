"""One odd linearization for all thirteen secondary weights of chart A."""

from twentynine import SEEDS, L, U, W, Y, check, ctx, k, q, upstream, zero

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Input b, followed by the six seed columns used in twentynine.py.
DATA = """
2 1.5239582167144394 1.0004303550838791 -0.08372241878240538 6.842876488410594 3.450236825415842 22.91355100193859
2 0.4732709696383442 0.5034126557935182 0.13250209979734684 -20.036857128953447 -33.47284277671346 -41.47236440868512
3 1.0845688151328736 -0.31152287956572117 -0.472098057147471 -24.32697450789639 -435.6713037640683 -148.0618553539677
4 22.45148858617255 1.1772691287324084 1.839938173878821 -4.53090040214845 225.64192027953763 39.633529003389256
4 3.4151443598567974 2.5716643752375177 1.3572898069890629 72.70402622343111 -0.3731270796812955 -511.25730495021867
5 0.8884368771398851 0.9499901491939619 0.29017587896241626 -2410.8609547563324 -18182.373779097084 -7474.671413616398
6 84.86153406855205 2.0193871386118754 1.3791011453189423 17.588203560505008 2959.0250148355194 564.0501230820039
6 0.39560058020389527 0.6650607719420116 0.03580739968555 -9664.139667125466 -1111.0218177867116 -11929.015038090825
7 152.21398003404295 4.496476761475414 -2.1836139791250133 3.54229172758021 -9.293429106736097 -12.70700582416562
8 31.486892327583863 2.497323053732497 2.3317241563330975 -13.035328793176783 2301.7758907231932 506.0202034126759
8 9.438742185758088 0.20004449946230052 0.17576794150056715 -1107.2660258626381 -196.2727626230955 -5214.671369852437
9 0.31340709570555925 0.2538009195496686 -0.22277417241929512 505561.24190299865 7111814.313872171 1174032.0724567485
10 498.6483267746431 -11.956710685467334 -17.505736159050432 0.18377849676910146 -16.365749867610344 1.2496490746926159
10 0.549517226212396 0.29355077625573756 0.03381877840226649 -12976156.686464392 -1351680.360822898 -44069369.91989761
11 2.6072067476481644 1.5462884169922757 -0.7091291398675084 12136.689623868473 101869.32170976338 -68125.65069646883
12 0.7536810412960446 2.256393860012862 1.004572840478295 -10345858.20429171 -26808059.726443928 28013039.807790898
12 0.4891242095920881 0.33644520630566244 0.048335908372389276 -18770041.1263425 -917109.4323571648 -60023627.533341030867
13 0.592922963160972 0.7702779366816164 0.20471001190353938 170079696.50779495 1888667641.7758822 794981367.898120992722
"""

WEIGHTS = (
    [8, 14, 15, 12, 24, 3, 2]
    + [16 - i for i in range(15)]
    + [32 - i for i in range(3, 16)]
)
ODD = list(range(20, 7, -2)) + list(range(34, 21, -2))
assert [WEIGHTS[j] for j in ODD] == list(range(3, 30, 2))


def principal():
    import a_shift_high as sh

    args = list(sh.ctx.gens())
    args[6] = (sh.S[14] - sh.a) / 4
    args[5] = (sh.S[13] - sh.b) / 4

    def split(poly, weight):
        parts = [zero for _ in ODD]
        for powers, c in poly.compose(*args).terms():
            assert not powers[23]  # Free output R4 is absent.
            assert sum(a * b for a, b in zip(WEIGHTS, powers)) == weight
            odd = sum(a for a, b in zip(powers, WEIGHTS) if b % 2)
            assert odd >= weight % 2
            if odd != weight % 2 or any(
                powers[j] for j in range(7, 35) if j not in ODD
            ):
                continue
            term = ctx.from_dict({(*powers[:6], powers[20]): c})
            b = sum(i * powers[j] for i, j in enumerate(ODD))
            parts[b] += term
        return parts

    parts = [
        split(f, d)
        for f, d in zip([*sh.ee, sh.T, sh.L], (29, 38, 39, 41, 65, 65, 67, 5, 17))
    ]
    assert parts[1][0].derivative(4) == 2 * U
    assert not any(parts[1][1:])
    assert parts[7][0] == 3 * q / 4 and parts[7][1] == 1 and not any(parts[7][2:])
    for b in range(1, 14):
        *rows, T, lam = [v[0] + v[b] for v in parts]
        assert (
            lam
            == T * L
            - k * (12 * (b == 1) + 32 * (b == 2) - Y + 5 * q + 64 * (b == 3)) / 128
            - int(b == 7) * ctx.constant(1) / 2
        )
        m = lam - q * U - W
        hp = 2 * U * W * T + 2 * m * (q * U + W) + 3 * m * m
        hl = 2 * U * W * T + m * lam
        yield rows, [k, U, W, Y, m, hp, hl]


def verify():
    upstream()
    seeds = {1: [SEEDS[0]]}
    for entry in DATA.strip().splitlines():
        idx, *row = entry.split()
        seeds.setdefault(int(idx), []).append(row)
    floors = [
        [-1],
        [22, -42],
        [-149],
        [39, -512],
        [-7475],
        [564, -11930],
        [-13],
        [506, -5215],
        [1174032],
        [1, -44069370],
        [-68126],
        [28013039, -60023628],
        [794981367],
    ]
    count = 0
    for b, (rows, guards) in enumerate(principal(), 1):
        count += 1
        signs = set()
        found = []
        for seed in seeds[b]:
            print("b", b, flush=True)
            v, _ = check(rows, guards, seed)
            signs.add(1 if v > 0 else -1)
            from flint import fmpq

            r = fmpq(1, 10**53)
            assert (v - r).floor() == (v + r).floor()
            found.append(int(v.floor()))
        assert floors[b - 1] == found
        assert signs and (signs == {-1, 1} or b % 2)
    assert count == 13
    print("All thirteen odd weights, both relative signs.")


if __name__ == "__main__":
    verify()
