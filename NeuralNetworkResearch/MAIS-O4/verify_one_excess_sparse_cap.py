"""Exact constants for the one-excess endpoint through q = 1/(2000 m²)."""

from fractions import Fraction as Q

q, mq = Q(1, 18000), Q(1, 6000)
S = 1-q
a_min, a_max, b = Q('.984'), Q('1.016'), Q('.0088')
d_sq = q/(3*(1-mq))
assert (1-a_min)**2 > 12*d_sq
assert (a_max-1)**2 > 3*(a_max+1)**2*d_sq
assert b*b > 4*a_max*a_max*d_sq
assert (a_min+1)/(3*a_min*a_min) < Q(3, 4)
assert 1-4*Q(3, 4)*b > Q('.97')
assert Q('2.1')**2 > 4/Q('.97') and Q('3.6')**2 > 12/Q('.97')
assert 3*Q('2.1')**2 < Q('3.7')**2 and Q('3.7')/a_min < Q('3.8')

r = Q('.00746')
assert r*r > mq/(3*(1-mq))
assert Q('.5775')**2 > 1/(3*(1-mq)) and Q('1.1')**2 > 1/Q('.97')
assert 2*Q('.51')*Q('3.6') < Q('3.7') and a_max/(4*a_min) < Q('.51')**2
assert Q(26, 45)**2 > Q(1, 3) and Q(99, 70)**2 > 2
assert Q('1.1')+2*Q('3.7')*Q(26, 45) < Q('5.5')
assert a_max*Q('3.8')*Q(99, 70) < Q('5.5')
assert (1-Q('5.5')*r)*Q('.65') > Q('.5775')+Q('5.5')*r
assert Q('.65')**2*3/2 < Q('.8')**2
assert Q('1.1')+Q('3.7')*Q(26, 45)+a_max*5*Q('3.8')**2*Q('.65')*Q(99, 70)*r < Q('3.75')

pair_excess_per_mq = Q('15.1')
assert (1+Q('3.75')**2/S)/(1-mq) < pair_excess_per_mq
epsilon = pair_excess_per_mq*mq
detachment = pair_excess_per_mq/2000
detachment /= 1-detachment
positive_norm = Q('3.8')*r
weak_squared = (1+positive_norm)**2*(epsilon+detachment+detachment**2)+positive_norm**2/2
assert weak_squared < Q('.0113') and a_max*a_max*weak_squared < Q('.11')**2
assert (1-5*positive_norm**2)*(1-detachment)*a_min > Q('.97')

weak = Q('.11')
assert b+mq*weak/2 < Q('.0089')
assert (a_min+1)/a_min**2 < Q('2.1') and 2/a_min < 3
v_over_q = Q(1, 3)-q/4
assert (Q(1, 4)+q*q/8)/v_over_q < Q('.751')
assert (1-mq)*(1-Q('2.1')*(Q('.0089')+Q('.751')*weak/3))-3*mq/2 > Q('.92')
error = (a_max-1)/2+Q('.0089')+2*a_max/a_min*((a_max-1)*a_max/4+Q('.0089')/3)
assert 2*Q('.97')/3-Q('.97')**2/2+error < Q('.21')
assert 2*weak_squared < (1-Q('.84'))**2
assert weak_squared/Q('.84') < Q('.014')
ratio = (1+Q('.014')/(4*(1-Q('.014'))))/(a_min*Q('.84'))
assert ratio**2*a_max/a_min < Q('1.25')**2
assert (Q('1.84')*v_over_q-2*Q('.21')*Q('1.25'))*a_min/Q('1.25') > Q('.069')
print("Exact rational constants for q <= 1/(2000 m^2): PASS")
