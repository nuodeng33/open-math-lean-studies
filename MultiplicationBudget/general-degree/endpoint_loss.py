"""Integer mesh certificate in ENDPOINT-LOSS.md. Stdlib only."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def lower(i, N, S):
    if 2 * i < N:
        return 0
    if 3 * i <= 2 * N:
        return S * (4 * i - 2 * N) // i
    if i <= N:
        return S * (10 * N * i - 5 * i * i - 4 * N * N) // (i * i)
    return S


def certificate(N=256, S=10**6):
    prefix = [0]
    for i in range(2 * N):
        m = min(lower(i, N, S), lower(i + 1, N, S))
        assert m >= 0
        prefix.append(prefix[-1] + m)
    numerator = 0
    for i in range(2 * N):
        j = min(i, (i + 2) // 2)
        numerator += max(
            0, 7 * S * (5 * (i + 1) - 2 * N) - 50 * (prefix[i] - prefix[j])
        )
    loss = Q(numerator, 35 * N * N * S)
    assert loss < Q(9, 100)
    assert Q(693, 1000) < 2 * sum(Q(1, i * 3**i) for i in (1, 3, 5))
    total = Q(2500, 693) - 3 + Q(24, 25) + loss
    assert total < Q(5, 3)
    print("mesh numerator / denominator", numerator, 35 * N * N * S)
    print("low remainder <", total, "< 5/3")


if __name__ == "__main__":
    certificate()
