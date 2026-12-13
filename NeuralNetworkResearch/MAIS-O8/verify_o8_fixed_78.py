"""Fixed-sign masks on all nonnegative-probe residual rays at L=7,8."""
from fractions import Fraction as Q
from verify_o8_angular_lists import detect
from verify_o8_bounded_offsets import data, dot, n2


def reduce_masks(L, e, u, s):
    D = data(L)
    w = lambda x: e.numerator+int(x[2] == L)*L*(e.denominator-e.numerator)
    strict = [(x, y) for x, y in D if dot(x, u) > 0]
    ties = [(x, y) for x, y in D if dot(x, u) == 0]
    h = tuple(sum(s*y*w(x)*x[k] for x, y in strict) for k in range(3))
    free = set(range(len(ties)))
    while True:
        for i in sorted(free):
            X = ties[i][0]
            a = dot(h, X)
            increments = [s*y*w(z)*dot(z, X) for j in free for z, y in [ties[j]]]
            if a+sum(min(0, v) for v in increments) > 0:
                free.remove(i)
                break
            if a+sum(max(0, v) for v in increments) < 0:
                free.remove(i)
                z, y = ties[i]
                h = tuple(h[k]+s*y*w(z)*z[k] for k in range(3))
                break
        else:
            break
    assert len(free) <= 1
    if not free:
        return None
    X, y = ties[free.pop()]
    if s == y:
        return X[1:], 'matched'
    alpha = Q(dot(h, X), w(X)*n2(X))
    assert 0 <= alpha <= 1
    return X[1:], str(alpha)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    found = set()
    count = 0
    for L in (7, 8):
        for e, rays in detect(L)[5].items():
            for u in rays:
                for sign in (1, -1):
                    count += 1
                    result = reduce_masks(L, e, u, sign)
                    if result:
                        assert sign == 1
                        found.add((L, str(e), u, *result))
    assert count == 64
    assert found == {
        (7, '147/173', (-7, 2, 1), (3, 1), '31/77'),
        (7, '42/61', (39, -2, -5), (7, 5), '13/18'),
        (8, '1184/1247', (-8, 3, 2), (2, 1), '55/222'),
        (8, '2/3', (17, -1, -2), (5, 6), 'matched'),
    }
    print('directions and orientations', count, 'one gate left', len(found))
