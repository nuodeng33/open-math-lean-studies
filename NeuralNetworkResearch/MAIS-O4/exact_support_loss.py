"""Exact conditional cube moments for rational tied ReLU models."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod


def positive_part_moment(coefficients, bias, power):
    coefficients = tuple(Q(g) for g in coefficients if g)
    return sum(
        sign * max(Q(0), vertex)**(power+len(coefficients))
        for sign, vertex, _ in vertices(coefficients, Q(bias))
    ) / normalization(coefficients, power)


def vertices(coefficients, bias):
    for mask in product((0, 1), repeat=len(coefficients)):
        vertex = bias+sum(g*endpoint for g, endpoint in zip(coefficients, mask))
        sign = (-1)**(len(coefficients)-sum(mask))
        yield sign, vertex, mask


def normalization(coefficients, power):
    degree = power+len(coefficients)
    return Q(factorial(degree), factorial(power))*prod(coefficients)


def conditional_output(coefficients, bias, target):
    """Return the square moment and twice the target-output moment.

    The coefficients are indexed by continuously sampled features in the
    conditional support. Use target=None if the target is inactive.
    """
    active = tuple((i, Q(g)) for i, g in enumerate(coefficients) if g)
    indices = tuple(i for i, _ in active)
    weights = tuple(g for _, g in active)
    degree = 2+len(weights)
    denominator = normalization(weights, 2)
    if target is None or target not in indices:
        square = positive_part_moment(weights, bias, 2)
        cross = Q(0) if target is None else positive_part_moment(weights, bias, 1)
        return square, cross

    own = indices.index(target)
    numerator, partial = Q(0), Q(0)
    for sign, vertex, mask in vertices(weights, Q(bias)):
        if vertex > 0:
            numerator += sign*vertex**degree
            if mask[own]:
                partial += sign*degree*vertex**(degree-1)
    square = numerator/denominator
    return square, partial/denominator-square/weights[own]


def model_loss(gram, biases, q):
    """Evaluate loss exactly, including supports with zero Gram entries."""
    q = Q(q)
    m = len(biases)
    result = m*q/3
    for mask in product((0, 1), repeat=m):
        support = tuple(i for i, present in enumerate(mask) if present)
        weight = q**len(support)*(1-q)**(m-len(support))
        if not weight:
            continue
        for i, (row, bias) in enumerate(zip(gram, biases)):
            target = support.index(i) if mask[i] else None
            square, cross = conditional_output(tuple(row[j] for j in support), bias, target)
            result += weight*(square-cross)
    return result


def affine_simplex_loss(n, m, q):
    q = Q(q)
    S, mean, own = 1-q, q/2, Q(n, n+1)
    v = q/3-q*q/4
    intercept = -mean
    weight = Q(1, n+1)

    def tail(power):
        return sum(
            comb(n, ell)*q**ell*S**(n-ell)
            * positive_part_moment((weight,)*ell, intercept, power)
            for ell in range(n+1)
        )

    return (m-n)*v-(n+1)*(S*tail(2)+q*(own+1)*tail(3)/(3*own*own))


def check_exact_losses():
    for q in (Q(1,20), Q(1,2), Q(2,3), Q(4,5), Q(2999,3000), Q(1)):
        S, mean, v = 1-q, q/2, q/3-q*q/4
        pure = ((1,0,0), (0,1,0), (0,0,0))
        assert model_loss(pure, (0,0,mean), q) == v
        t = (8-5*q)/(8-6*q)
        pair = ((t,-t), (-t,t))
        assert model_loss(pair, (0,0), q) == q*q/3-q**3/(24*(4-3*q))
        for n in range(2,6):
            m = n+2
            projection = tuple(
                tuple(Q(int(i==j))-Q(1,n+1) if max(i,j)<=n else 0 for j in range(m))
                for i in range(m)
            )
            exact = affine_simplex_loss(n, m, q)
            assert model_loss(projection, (mean,)*m, q) == exact
            saving = (n+1)*(S+q/16)*(q/16)**n*(Q(7*n,8*(n+1))-mean)**2
            assert exact <= (m-n)*v-saving < (m-n)*v
        if q >= Q(2,3):
            d0 = 2-3*q/2
            assert affine_simplex_loss(2, 3, q) == v-S*q*q*d0**4/36-q**3*d0**5/144


def check_second_planar_jump_trial():
    columns = ((Q(6, 5), 0), (0, 1), (-Q(7, 10), -Q(7, 10)), (Q(17, 20), -Q(17, 20)))
    gram = tuple(tuple(x*u+y*v for u, v in columns) for x, y in columns)
    biases = (-Q(1, 2), 0, 0, -Q(1, 2))
    quadratic = 942960674826681262
    linear = -3224161382709591795
    constant = 446609864783949300
    denominator = 2956176350568000000

    def numerator(q):
        return quadratic*q*q+linear*q+constant

    assert all(row.count(0) == 1 for row in gram)
    assert all(2*gram[i][j]**2 == gram[i][i]*gram[j][j]
               for i in range(4) for j in range(i) if gram[i][j])
    for q in (Q(0), Q(1, 3), Q(2, 3), Q(1)):
        variance = q/3-q*q/4
        gap = variance-model_loss(gram, biases, q)
        assert gap == q*numerator(q)/denominator
    assert numerator(Q(7, 50)) > 0 > numerator(Q(3, 20))
    assert 2*quadratic*Q(3, 20)+linear < 0

    def strengthened_numerator(q):
        return 224*numerator(q)+9*denominator*q*(2-q)

    assert Q(1, 2) < Q(5, 7)**2
    cutoff_hi = Q(157, 1000)
    assert strengthened_numerator(Q(156, 1000)) > 0 > strengthened_numerator(cutoff_hi)
    assert 224*quadratic-9*denominator > 0
    assert 224*(2*quadratic*cutoff_hi+linear)+18*denominator*(1-cutoff_hi) < 0

    t_lo,t_hi = Q(38268,100000),Q(38269,100000)
    assert (1-2*t_lo*t_lo)**2 > Q(1,2) > (1-2*t_hi*t_hi)**2
    assert min(Q(3,8),(1+2*t_lo**2-2*t_hi**3-4*t_hi**4+8*t_lo**6)/3) > Q(93,250)
    assert (2-Q(5,7))/12 > Q(93,1000)

    def sparse_pair_numerator(q):
        return 2000*(1+q)*numerator(q)+93*denominator*q*(8-11*q+5*q*q)

    cutoff_hi = Q(191,1000)
    assert sparse_pair_numerator(Q(190,1000)) > 0 > sparse_pair_numerator(cutoff_hi)
    cubic = 2000*quadratic+465*denominator
    square = 2000*(quadratic+linear)-1023*denominator
    first = 2000*(linear+constant)+744*denominator
    assert cubic > 0 > square
    assert 3*cubic*cutoff_hi**2+first < 0


def check_second_rational_square():
    from sympy import interpolate, symbols
    from verify_four_line_cap import bernstein_lower_bound

    columns = ((Q(43,50),0), (0,Q(103,100)), (-Q(73,100),-Q(73,100)), (Q(61,100),-Q(61,100)))
    gram = tuple(tuple(x*u+y*v for u,v in columns) for x,y in columns)
    biases = (-Q(1,25), Q(3,100), Q(3,100), -Q(1,25))
    assert all(row.count(0) == 1 for row in gram)
    assert all(2*gram[i][j]**2 == gram[i][i]*gram[j][j]
               for i in range(4) for j in range(i) if gram[i][j])
    q, dummy = symbols("q dummy")
    loss = interpolate([(t,model_loss(gram,biases,t)) for t in (Q(0),Q(1,3),Q(2,3),Q(1))],q)
    difference = (1+q)*(q/3-q*q/4-loss)+Q(93,2000)*q*q*(8-11*q+5*q*q)
    intervals = ((Q(9,50),Q(269,1000)),(Q(0),Q(1)))
    assert bernstein_lower_bound(difference,(q,dummy),intervals) > 0


def cyclic_trial_loss(q, row, bias):
    """Loss when every row is a cyclic relabeling of the first row."""
    from sympy import expand

    width = len(row)
    losses = [Q(0)] * (width + 1)
    for support in product((0, 1), repeat=width):
        entries = tuple(value for value, on in zip(row, support) if on)
        square, cross = conditional_output(entries, bias, 0 if support[0] else None)
        losses[sum(support)] += width * (Q(support[0], 3) + square - cross)
    return expand(sum(value * q**k * (1-q)**(width-k) for k, value in enumerate(losses)))


def pentagon_trial_loss(q, norm_sq, bias):
    epsilon = Q(1,10**6)
    root_hi = 2236068*epsilon
    assert (root_hi-epsilon)**2 < 5 < root_hi**2
    assert (1+root_hi)**2/16 < Q(2,3)
    inner,outer = norm_sq*(root_hi-1)/4,-norm_sq*(1+root_hi)/4
    assert norm_sq/4 < 1 and norm_sq+2*inner < 3
    row = (norm_sq,inner,outer,outer,inner)
    loss = cyclic_trial_loss(q, row, bias)
    assert loss.subs(q,0) == 0
    return loss,60*epsilon*q


def check_third_planar_jump_trial():
    from sympy import cancel, symbols
    from verify_four_line_cap import bernstein_lower_bound, upper_bound

    q,dummy = symbols("q dummy")
    sparsity = 1-q
    loss,error = pentagon_trial_loss(q,Q(9,8),-Q(33,200))
    variance = q/3-q*q/4
    scaled_four_floor = q*q*(sparsity**2*(1+2*q+3*sparsity)
                            +(q*sparsity+q*q/3)*(1+2*q))/6
    # The four-line geometric replay raises the sum of pair errors from 1/6 to 21/100.
    pair_factor = Q(63,50)
    margin = cancel(((1+2*q)*(variance-loss-error)+pair_factor*scaled_four_floor)/q)
    intervals = ((Q(0),Q(173,1000)),(Q(0),Q(1)))
    assert bernstein_lower_bound(margin,(q,dummy),intervals) > 0
    zero_column_margin = cancel(((1+2*q)*variance-pair_factor*scaled_four_floor)/q)
    assert bernstein_lower_bound(zero_column_margin,(q,dummy),intervals) > 0

    # The unrestricted four-column pair bound is enough to force at least five
    # stored columns in every unrestricted optimum for this smaller q-range.
    uncapped_factor = Q(25,27)
    uncapped_range = ((Q(0),Q(79,500)),(Q(0),Q(1)))
    uncapped_margin = cancel(((1+2*q)*(variance-loss-error)+uncapped_factor*scaled_four_floor)/q)
    assert bernstein_lower_bound(uncapped_margin,(q,dummy),uncapped_range) > 0

    loss,error = pentagon_trial_loss(q,Q(7,5),-Q(29,100))
    assert Q(1,3)-upper_bound(Q(4,5)) > Q(3,25)
    positive_edge_floor = Q(3,25)*q*sparsity**4-q*q*sparsity**3/4
    margin = cancel((positive_edge_floor-loss-error)/q)
    intervals = ((Q(0),Q(1,100)),(Q(0),Q(1)))
    assert bernstein_lower_bound(margin,(q,dummy),intervals) > 0


@cache
def two_leakage_cost_lower(u):
    from verify_five_line_cap import leakage, numerator

    if u >= 1:
        return Q(1,3)-Q(1,3)/(1+2*u*u)
    thresholds = [u*Q(i,512) for i in range(513)]
    gain = max(numerator(lo)/(12*(1+leakage(u,hi)))
               for lo,hi in zip(thresholds,thresholds[1:]))
    return Q(1,3)-gain


def check_pentagon_two_edge_bound():
    from sympy import cancel, symbols
    from verify_four_line_cap import bernstein_lower_bound

    knots = (Q(4,5),Q(17,20),Q(9,10),Q(1),Q(23,20),Q(13,10),Q(3,2),Q(2))
    assert (8*Q(13,20)-3)**2 < 5
    for lo,hi in zip(knots,knots[1:]):
        assert two_leakage_cost_lower(lo)+two_leakage_cost_lower(Q(13,20)/hi) > Q(7,25)
    assert two_leakage_cost_lower(Q(2)) > Q(7,25)

    q,dummy = symbols("q dummy")
    sparsity = 1-q
    loss,error = pentagon_trial_loss(q,Q(5,4),-Q(6,25))
    floor = Q(7,25)*q*sparsity**4-Q(3,8)*q*q*sparsity**3
    margin = cancel((floor-loss-error)/q)
    intervals = ((Q(0),Q(3,50)),(Q(0),Q(1)))
    assert bernstein_lower_bound(margin,(q,dummy),intervals) > 0


def check_pentagon_orientation_trials():
    from sympy import cancel, symbols
    from verify_four_line_cap import bernstein_lower_bound

    q, dummy = symbols("q dummy")
    trials = (
        (Q(0), Q(41, 500), Q(1, 3), Q(5, 4), -Q(6, 25)),
        (Q(41, 500), Q(87, 1000), Q(349, 1000), Q(123, 100), -Q(1097, 5000)),
    )
    for lo, hi, floor, norm_sq, bias in trials:
        loss, error = pentagon_trial_loss(q, norm_sq, bias)
        margin = cancel((floor * q * (1-q)**4 - loss - error) / q)
        assert bernstein_lower_bound(margin, (q, dummy), ((lo, hi), (Q(0), Q(1)))) > 0


def check_six_line_cap_exclusion():
    from sympy import cancel, symbols
    from verify_five_line_cap import profile_bounds
    from verify_four_line_cap import bernstein_lower_bound

    q, dummy = symbols("q dummy")
    S = 1-q
    variance = q/3-q**2/4
    own = Q(43, 25)
    row = tuple(own * x for x in (1, Q(1, 2), -Q(1, 2), -1, -Q(1, 2), Q(1, 2)))
    loss = cyclic_trial_loss(q, row, -own * Q(7, 20))
    # These are the pentagon root brackets checked by verify_five_line_cap.
    (lo_gain, hi_gain), _ = profile_bounds(
        (Q(30901699, 10**8), Q(30901700, 10**8)),
        (Q(2060600, 10**7), Q(2060601, 10**7)), 2,
    )
    assert 0 < lo_gain <= hi_gain
    pentagon_floor = Q(79, 1000)
    assert 5*(Q(1, 3)-hi_gain) > pentagon_floor
    five_columns = variance + pentagon_floor*q*S**4 - Q(5, 4)*q**2*S**3
    # The last column uses the path lower bounds in verify_six_line_path.cjs.
    regimes = (
        (Q(867, 1000), Q(1, 500), Q(43, 50), Q(493, 1000), Q(153, 1000), Q(1, 50), Q(4178, 10000)),
        (Q(7, 8), Q(19, 1000), Q(814, 1000), Q(432, 1000), Q(14, 100), Q(9, 1000), Q(3475, 10000)),
    )
    for cap, delta, high, low, edge_floor, endpoint, path_floor in regimes:
        # Enclose cos(pi/6), then apply the quadratic and cubic trigonometric bounds.
        cos_lo = Q(43301, 50000)
        assert cos_lo**2 < Q(3, 4) < cap**2
        assert cos_lo*(1-delta**2/2) + (delta-delta**3/6)/2 > cap
        assert cos_lo*(1-(5*delta)**2/2) - 5*delta/2 > high
        assert (1-(4*delta)**2/2)/2 - cap*4*delta > low
        assert delta < Q(3, 42)

        end = Q(3)
        assert two_leakage_cost_lower(end)/2 > edge_floor
        pending = [(high, end)]
        while pending:
            lo, hi = pending.pop()
            if (two_leakage_cost_lower(lo) + two_leakage_cost_lower(high**2/hi))/2 >= edge_floor:
                continue
            assert hi-lo > Q(1, 10000)
            mid = (lo+hi)/2
            pending.extend(((lo, mid), (mid, hi)))

        three_high_edges = 3*edge_floor*q*S**5 - Q(9, 8)*q**2*S**4
        path = path_floor*q*S**5
        intervals = ((Q(0), endpoint), (Q(0), Q(1)))
        for comparison in (three_high_edges, path, five_columns, 2*variance):
            assert bernstein_lower_bound(cancel((comparison-loss)/q), (q, dummy), intervals) > 0


if __name__ == "__main__":
    check_exact_losses()
    check_second_planar_jump_trial()
    check_second_rational_square()
    check_third_planar_jump_trial()
    check_pentagon_two_edge_bound()
    check_pentagon_orientation_trials()
    check_six_line_cap_exclusion()
    print("exact support losses, packing jumps, pentagon orientations and six-line exclusion passed")
