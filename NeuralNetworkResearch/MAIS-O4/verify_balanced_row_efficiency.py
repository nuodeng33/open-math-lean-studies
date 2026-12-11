"""Exact guard checks for the balanced row-efficiency correction."""

from fractions import Fraction as Q


BALANCE_WIDTH = Q(1,50)
BALANCE_START = 1-BALANCE_WIDTH
BALANCE_RAMP_TOP = Q(11,20)
BALANCE_RAMP_WIDTH = Q(1,10)
BALANCE_LOW_TOP = 3*BALANCE_WIDTH


def verify_balanced_efficiency():
    """Check the constants in the three-row budget argument.

    Let V=((p-BALANCE_START)_+/BALANCE_WIDTH)^2. The first charge
    H1 is the clipped linear ramp with top BALANCE_RAMP_TOP and width
    BALANCE_RAMP_WIDTH. The second charge H2 is the clipped square
    of (BALANCE_LOW_TOP-p)_+/BALANCE_WIDTH.

    With one positive V, write p_high=1-delta. The other two p values
    sum to at most 1+delta. Complementarity and the ramp's Lipschitz
    bound give total H1 at least 1-delta/BALANCE_RAMP_WIDTH, which
    dominates V. With two positive rows the remaining p is at most
    2*BALANCE_WIDTH and both charges saturate. Three positives are
    excluded by sum(p)<=2.
    """
    assert 0<BALANCE_WIDTH<=BALANCE_RAMP_WIDTH
    assert 2*BALANCE_RAMP_TOP-BALANCE_RAMP_WIDTH==1
    assert 3*BALANCE_START>2
    assert 2*BALANCE_WIDTH<=BALANCE_RAMP_TOP-BALANCE_RAMP_WIDTH
    assert BALANCE_LOW_TOP-2*BALANCE_WIDTH==BALANCE_WIDTH
    assert max(BALANCE_RAMP_TOP,BALANCE_LOW_TOP)<Q(4,5)
