"""Replay finite identities used in the group-decay manuscript (Python 3)."""

from fractions import Fraction
from itertools import combinations, permutations, product


def compose(left, right):
    return tuple(left[index] for index in right)


def sign(permutation):
    inversions = sum(a > b for a, b in combinations(permutation, 2))
    return (-1) ** inversions


def check_s3_rectangles():
    """Enumerate all balanced rectangles and compare with the four sign cosets."""
    group = tuple(permutations(range(3)))
    halves = tuple(combinations(group, len(group) // 2))
    cosets = tuple(
        frozenset(element for element in group if sign(element) == label)
        for label in (-1, 1)
    )
    observed = set()
    for left, right in product(halves, repeat=2):
        outputs = frozenset(compose(a, b) for a, b in product(left, right))
        if len(outputs) == len(group) // 2:
            observed.add((frozenset(left), frozenset(right), outputs))
    expected = {
        (left, right, cosets[(1 + sign(next(iter(left))) * sign(next(iter(right)))) // 2])
        for left, right in product(cosets, repeat=2)
    }
    assert observed == expected
    print("PASS: S3 balanced product rectangles are exactly the sign coset pairs")


def check_sign_witness(size, group, multiply, character):
    """Take h=1 and remove the factor sqrt(2) from the readout."""
    assert sum(character(element) for element in group) == 0
    for left_phase, right_phase in product((-1, 1), repeat=2):
        correlation_sum = 0
        for a, b in product(group, repeat=2):
            gate = max(0, left_phase * character(a) + right_phase * character(b))
            readout = left_phase * right_phase * character(multiply(a, b))
            correlation_sum += gate * readout
        correlation_scaled = Fraction(correlation_sum, size**2)
        assert correlation_scaled == Fraction(1, 2)
        scaled_norm_squared = 4 * size
        assert 2 * (correlation_scaled / scaled_norm_squared) ** 2 == Fraction(
            1, 32 * size**2
        )
    print(f"PASS: sign witness gives the sharp squared threshold at group order {size}")


def check_odd_cycle_counts():
    for p in range(3, 102, 2):
        k = (p - 1) // 2
        counts = [0] * p
        for a, b in product(range(k), repeat=2):
            counts[(a + b) % p] += 1
        mean = Fraction(k**2, p)
        centered_squared = sum((count - mean) ** 2 for count in counts)
        assert sum(counts) == k**2
        assert sum(count**2 for count in counts) == Fraction(2 * k**3 + k, 3)
        assert centered_squared == Fraction((p**2 - 1) * (p**2 + 3), 48 * p)
        assert centered_squared / (2 * p**5) == Fraction(
            (p**2 - 1) * (p**2 + 3), 96 * p**6
        )
    print("PASS: odd cyclic pair counts and squared lower bounds for 3 <= p <= 101")


def check_ray_gradients():
    """Check the two-coset gradients at rational sample softmax sign means."""
    for g, t in product((2, 6, 120), (Fraction(0), Fraction(1, 3), Fraction(9, 10))):
        alpha = (1 - t) / 2
        for a in (-1, 1):
            row_terms = []
            for b in (-1, 1):
                if a == b == 1:
                    row_terms.append(t - a * b)
                elif a != b:
                    row_terms.append(-alpha * a * b)
            grad_u_scaled = sum(row_terms) / (2 * g)
            assert grad_u_scaled == -a * (1 - t) / (4 * g)
        for c in (-1, 1):
            prob = (1 + c * t) / g
            correct_frequency = Fraction(2, g) if c == 1 else 0
            grad_w_scaled = (prob - correct_frequency) / 2
            assert grad_w_scaled == -c * (1 - t) / (2 * g)
    print("PASS: critical sign-ray gradient identities at rational samples")


def check_ray_norm_prefactor():
    """Convert the asymptotic for h to the asymptotic for the parameter norm."""
    for g in (2, 6, 120):
        # At h=1, the two input norms each contribute g and the output 2g.
        norm_squared_per_h_squared = g + g + 2 * g
        # The inverse-square derivative tends to 2/g.
        t_times_h_squared_limit = 1 / Fraction(2, g)
        assert norm_squared_per_h_squared * t_times_h_squared_limit == 2 * g**2
    print("PASS: critical sign-ray squared norm prefactor is 2g^2")


if __name__ == "__main__":
    check_s3_rectangles()
    for degree in (3, 5):
        group = tuple(permutations(range(degree)))
        check_sign_witness(len(group), group, compose, sign)
    check_odd_cycle_counts()
    check_ray_gradients()
    check_ray_norm_prefactor()

