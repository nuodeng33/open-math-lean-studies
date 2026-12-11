"""Exact bounds in the explicit sparse orthogonal-block comparisons."""

from fractions import Fraction as Q

q = Q(1, 1000)
S = 1-q
initial_lower, initial_upper = Q(39, 50), Q(61, 50)
assert 8*q/(3*S**2) < Q(53, 1000)**2
assert q/(3*S**2) < Q(19, 1000)**2
assert (initial_lower+1)/(3*initial_lower**2) < 1
assert 1-4*Q(106, 1000) > Q(9, 16)
assert 12/Q(9, 16) < Q(14, 3)**2
assert 3*(1+2*Q(8, 3)**2)/initial_lower**2 < 76
assert 1-76*Q(19, 1000)**2 > Q(49, 50)**2
assert 76/(1+Q(49, 50)) < 39
assert initial_upper/(4*initial_lower) < Q(2, 3)**2
assert Q(7, 12)**2 > Q(1, 3) and Q(10, 7)**2 > 2

# Lipschitz discrepancy and the linear-in-q singleton localization.
M1 = (Q(19, 10) + Q(4, 3)*Q(14, 3)*Q(7, 12)
      + initial_upper*39*Q(10, 7)*Q(7, 12)*Q(19, 1000))
assert Q(19, 10)**2 > Q(32, 9) and M1 < Q(13, 2)
assert 4/(3*S**3) < Q(6, 5)**2
assert 1-q-q*q > 0  # S(1+q)^2 >= 1 throughout the interval.
assert 8**2 > Q(6, 5)*Q(13, 2)*8+Q(7, 10)
assert Q(14, 3)*8*q < Q(1, 25) and Q(8, 3)*8*q < Q(22, 1000)

lower, upper = Q(24, 25), Q(26, 25)
assert 1-4*Q(22, 1000)*(lower+1)/(3*lower**2) > Q(93, 100)
assert 12/Q(93, 100) < Q(18, 5)**2
assert 4/Q(93, 100) < Q(52, 25)**2
positive_norm_sq = 3*(1+2*Q(52, 25)**2)
assert positive_norm_sq < 29
assert positive_norm_sq/lower**2 < Q(63, 2)
assert 1-Q(63, 2)*(8*q)**2 > Q(99, 100)**2
assert Q(63, 2)/(1+Q(99, 100)) < 16
assert upper/(4*lower) < Q(21, 40)**2
M2 = (Q(147, 100) + Q(21, 20)*Q(18, 5)*Q(7, 12)
      + upper*16*Q(10, 7)*Q(7, 12)*8*q)
assert Q(147, 100)**2 > 2/Q(93, 100) and M2 < Q(19, 5)
d_scale = Q(19, 4)
assert d_scale**2 > Q(6, 5)*Q(19, 5)*d_scale+Q(7, 10)
assert Q(18, 5)*d_scale*q < Q(9, 500)
assert Q(52, 25)*d_scale*q < Q(1, 100)
epsilon = Q(31, 2000)
assert (1+Q(19, 5)**2*q/S)/S-1 < epsilon

# Exact pair-energy comparison and weak-edge bounds.
t = Q(1, 10)  # Equal weak entries at strong magnitude 49/50.
assert 1-2*t*t == Q(49, 50)
assert min(Q(9, 8),1+2*t*t-2*t**3-4*t**4+8*t**6)>1+epsilon
assert epsilon+Q(1, 50)+Q(1, 50)**2 < Q(19, 100)**2
a_min, a_max = Q(491, 500), Q(509, 500)
assert Q(19, 100)*(1+6*d_scale*q)*a_max < Q(1, 5)
assert 6*d_scale*q < Q(1, 5)  # Positive weak entries from their singleton budget.
assert Q(49, 50)*(1-16*(d_scale*q)**2)*a_min > Q(24, 25)

# Integrated curvature, pair-entry derivative, and restoring the pair.
curvature = (a_min+1)/a_min**2
v_over_q = Q(1, 3)-q/4
assert curvature < Q(103, 50) and 2/a_min < 3
assert (Q(1, 4)+q*q/8)/v_over_q < Q(19, 25)
assert 1-curvature*(Q(51, 5000)+Q(19, 25)/15) > Q(87, 100)
assert S*Q(87, 100)-q*Q(3, 2) > Q(43, 50)
assert Q(1, 100)+q*Q(1, 5) == Q(51, 5000)
b_pair = Q(1, 100)+q*Q(1, 5)/2
derivative = (Q(112, 625)+Q(9, 1000)+b_pair
              + 2*a_max/a_min*(Q(9, 500)*a_max/4+b_pair/3))
assert derivative < Q(11, 50)
assert (Q(1, 5)/a_min)**2 < Q(1, 24)
assert (1+Q(1, 92))*a_max/a_min**2 < Q(11, 10)
assert 2*Q(43, 50)*v_over_q > 2*Q(11, 50)*Q(11, 10)
assert (Q(43, 25)*v_over_q-Q(121, 250))*a_min/Q(11, 10) > Q(79, 1000)
assert 2*Q(1, 24)**2/Q(1, 3) == Q(1, 96)

# Explicit strict convexity of the minimizing antipodal pair.
assert Q(1, 2)*(initial_lower/2-Q(106, 1000))**2 > q/(3*S)
assert Q(4, 3)+Q(56, 9)*Q(7, 12) < 5
assert 10*Q(7, 12)/S < 6
assert Q(14, 3)*6*q < Q(3, 100)
assert Q(8, 3)*6*q <= Q(16, 1000)
pair_lower, pair_upper, bias_bound = Q(97, 100), Q(103, 100), Q(2, 125)
assert (Q(2, 3)-Q(1, 8))*(2-Q(1, 8)) > 1
assert (pair_lower+1)/(3*pair_lower**2) < Q(7, 10)
assert (pair_lower+2)/(3*pair_lower**3) < Q(11, 10)
assert (2*pair_lower+6)/(3*pair_lower**4) < 3
mixed = 3*Q(11, 10)*bias_bound**2
assert max(3*bias_bound**3+mixed,6*Q(7, 10)*bias_bound+mixed)<Q(7, 100)
assert Q(1, 8)-Q(7, 100) > Q(1, 20)
assert pair_upper/(2*pair_lower) < Q(27, 50)
assert pair_upper/(2*pair_lower**2) < Q(3, 5)
assert 2*(pair_upper+bias_bound) < Q(21, 10)
assert 4/pair_lower*(1+2*(1+Q(27, 50)))+2*Q(21, 10)*Q(3, 5) < 20
assert S/20 > 20*q
print("Exact rational constants for the q <= 1/1000 comparison: PASS")


def squared_length_box(d, lower, upper):
    """Verify the length box from the exact profiled singleton risk."""
    assert (1-lower)**2 >= 12*d*d
    assert (upper-1)**2 >= 3*(upper+1)**2*d*d


q = Q(1, 500)
S = 1-q
assert 4/(3*S**3) < Q(29, 25)**2
assert 2/(3*S*S*(1+S)) < Q(17, 50)
assert q/(3*S*S) < Q('.026')**2

# Bootstrap the same one-sided comparison with the profiled singleton bounds.
for d, a, A, b, gamma, p, kappa, m1, m2, M, next_d in (
    ('.026', '.909', '1.095', '.057', '.824', '39', '20', '1.56', '2.42', '4.45', '.0105'),
    ('.0105', '.963', '1.038', '.022', '.937', '32', '17', '1.462', '2.146', '3.79', '.009'),
    ('.009', '.968', '1.032', '.019', '.945', '31', '16', '1.456', '2.125', '3.72', None),
):
    d, a, A, b, gamma, p, kappa, m1, m2, M = map(Q, (d, a, A, b, gamma, p, kappa, m1, m2, M))
    squared_length_box(d, a, A)
    assert 2*A*d < b
    assert 1-4*(a+1)*b/(3*a*a) > gamma
    assert 3*(1+8*A*A)/(a*a) < p
    assert 0 < p/kappa-1 < 1 and 1-p*d*d > (p/kappa-1)**2
    assert m1*m1 > 2/gamma and m2*m2 > 4*A/(a*gamma)
    assert Q(49, 60)**2 > Q(2, 3)
    assert m1+m2+A*kappa*Q(49, 60)*d < M
    if next_d is not None:
        d_scale = Q(next_d)/q
        assert d_scale*d_scale > Q(29, 25)*M*d_scale+Q(17, 50)

eps, t = Q('.030'), Q('.963')
assert (1+M*M*q/S)/S-1 < eps
u_sq = (1-t)/2
assert u_sq < Q('.137')**2
assert 2*u_sq-2*u_sq*Q('.137')-4*u_sq**2+8*u_sq**3 > eps
assert eps+1-t+(1-t)**2 < Q('.262')**2
assert 1-t*t/(1+t) < Q('.53')
for old, new in (('.262', '.176'), ('.176', '.168')):
    lower_quadratic = 1-Q(old)+t*t/(1+t)
    assert (lower_quadratic-Q('.53')**2/lower_quadratic)*Q(new)**2 > eps
g, k = Q('.182'), Q('.93')
assert Q(2, 3)*p*d*d < Q('.041')**2
assert Q('.168')*(1+Q('.041'))*A < g
assert p*a*a*d*d < g*g
assert t*(1-kappa*d*d)*a > k

# Conditional derivative of the two-active pair, including both clipping tails.
z, hi, lo = Q('.0192'), Q('2.101'), Q('1.90')
assert b+q*g/2 < z
assert (a+1)/a**2 < hi and (A+1)/A**2 > lo
assert lo*(k/2-2*z/3) > Q(2, 3)
assert 1+lo*(z-2*k/3) < 0
tail = A-a+z
poly = (a-1)/2+z-2*k/3+lo*(z*z/2-2*z*k/3+k*k/4)
derivative = poly-hi*z**4/(12*k*k)-tail**2/(a*k)-hi*tail**3/(3*k)
assert derivative > -Q('.237')

r = (g/a)**2
restoration = Q(27, 25)
assert ((1+r/(4*(1-r)))/a)**2*(A/a) < restoration**2
assert b+q*g < Q('.0194')
ratio = Q('.752')
v_over_q = Q(1, 3)-q/4
assert (Q(1, 4)+q*q/8)/v_over_q < ratio
jensen = 2*v_over_q*(S*(1-hi*(Q('.0194')+ratio*g/3))-3*q/2)
assert (jensen-2*Q('.237')*restoration)*a/restoration > Q('.053')

# Refine the isolated pair directly and reuse the smaller-box convexity proof.
assert Q(1, 2)*(Q('.909')/2-Q('.057'))**2 > q/(3*S)
assert Q('2.20')**2 > 4*Q('1.095')/Q('.909')
assert (1+Q('2.20'))**2 < Q('3.60')**2*Q('.824')
assert Q(29, 25)*Q('3.60')*q < Q('.0084')
squared_length_box(Q('.0084'), Q('.970'), Q('1.030'))
assert 2*Q('1.030')*Q('.0084') < Q('.0174')
assert 1-4*Q('1.970')*Q('.0174')/(3*Q('.970')**2) > Q('.951')
assert Q('2.061')**2 > 4*Q('1.030')/Q('.970')
assert (1+Q('2.061'))**2 < Q('3.16')**2*Q('.951')
pair_d = Q(29, 25)*Q('3.16')*q
squared_length_box(pair_d, pair_lower, pair_upper)
assert 2*pair_upper*pair_d < bias_bound
assert S/20 > 20*q
print("Exact rational constants for the q <= 1/500 comparison: PASS")

q = Q(1, 200)
S = 1-q
assert q/(3*S*S) < Q('.0411')**2
assert Q(2, 3)-Q(1, 2)*Q(15, 26) < Q('.38')
assert 3*Q(15, 26)**2 < 1 and Q(128, 729) < Q(9, 50)

# First-variation comparison with a quadratic gate remainder.
for row in (
    ('.0411','.857','1.154','.0949','.680','48','24.6','2.45','3.431','2.815','2.310','110','1.692','.0201'),
    ('.0201','.930','1.073','.0432','.871','36','18.1','2.13','3.031','2.302','1.867','73','1.495','.0131'),
    ('.0131','.954','1.047','.0275','.921','33','16.6','2.04','2.948','2.184','1.744','65','1.454','.012'),
    ('.012','.958','1.043','.0251','.928','32','16.1','2','2.937','2.167','1.704','63','1.448',None),
):
    d,a,A,b,gamma,p,kappa,rho,m1,m2,m3,N,L = map(Q,row[:-1])
    squared_length_box(d,a,A)
    assert 2*A*d < b and 1-4*(a+1)*b/(3*a*a) > gamma
    assert 3*(1+8*A*A)/(a*a) < p and p*d*d < 1
    assert 0 < p/kappa-1 < 1 and 1-p*d*d > (p/kappa-1)**2
    assert rho*rho >= p/8 and rho >= kappa*d
    assert m1*m1 > 8/gamma and m2*m2 > 4*A/(a*gamma)
    assert m3*m3 > Q(2, 3)*(A*rho)**2
    assert N > Q('1.62')/(a*gamma)+Q('.76')*A*kappa+(m1+m2+m3)**2/a
    assert L*L > Q(35, 18)/gamma
    if row[-1] is not None:
        scale = Q(row[-1])/q
        assert (S-q*N)*scale**2 > L*scale+1/(3*S)

eps, t = Q('.0167'), Q('.98')
assert q/S+3*q*L*L/(4*(S-q*N)) < eps
assert 2*Q('.1')**2-2*Q('.1')**3-4*Q('.1')**4+8*Q('.1')**6 > eps
assert eps+1-t+(1-t)**2 < Q('.193')**2
assert 1-t*t/(1+t) < Q('.53')
for old,new in (('.193','.125'),('.125','.121')):
    low = 1-Q(old)+t*t/(1+t)
    assert (low-Q('.53')**2/low)*Q(new)**2 > eps
g,k = Q('.133'),Q('.936')
assert Q('.121')*(1+rho*d)*A < g and p*a*a*d*d < g*g
assert t*(1-kappa*d*d)*a > k
z,hi,lo = Q('.0255'),Q('2.134'),Q('1.877')
assert b+q*g/2 < z and b+q*g < Q('.0258')
assert (a+1)/a**2 < hi and (A+1)/A**2 > lo
assert lo*(k/2-2*z/3) > Q(2, 3) and 1+lo*(z-2*k/3) < 0
tail = (A-a)/2+z
poly = (a-1)/2+z-2*k/3+lo*(z*z/2-2*z*k/3+k*k/4)
assert poly-hi*z**4/(12*k*k)-tail**2/(a*k)-hi*tail**3/(3*k) > -Q('.244')
r = (g/a)**2
restoration = Q('1.095')
assert ((1+r/(4*(1-r)))/a)**2*(A/a) < restoration**2
v_over_q = Q(1, 3)-q/4
assert (Q(1, 4)+q*q/8)/v_over_q < Q('.754')
jensen = 2*v_over_q*(S*(1-hi*(Q('.0258')+Q('.754')*g/3))-3*q/2)
assert (jensen-2*Q('.244')*restoration)*a/restoration > Q('.032')

# Profile and Hessian bounds for the isolated pair on the larger interval.
assert 4/(3*S*S) < Q('1.161')**2
assert Q(1, 2)*(Q('.857')/2-Q('.0949'))**2 > q/(3*S)
assert Q('2.322')**2 > 4*Q('1.154')/Q('.857')
assert (1+Q('2.322'))**2 < Q('4.04')**2*Q('.680')
assert Q('1.161')*Q('4.04')*q < Q('.0236')
squared_length_box(Q('.0236'),Q('.918'),Q('1.086'))
assert 2*Q('1.086')*Q('.0236') < Q('.0513')
assert 1-4*Q('1.918')*Q('.0513')/(3*Q('.918')**2) > Q('.842')
assert Q('2.176')**2 > 4*Q('1.086')/Q('.918')
assert (1+Q('2.176'))**2 < Q('3.48')**2*Q('.842')
assert Q('1.161')*Q('3.48')*q < Q('.0203')
pair_lower,pair_upper,pair_bias = Q('.929'),Q('1.074'),Q('.044')
squared_length_box(Q('.0203'),pair_lower,pair_upper)
assert 2*pair_upper*Q('.0203') < pair_bias
assert (pair_lower+1)/(3*pair_lower**2) < Q('.75')
assert (pair_lower+2)/(3*pair_lower**3) < Q('1.22')
assert (2*pair_lower+6)/(3*pair_lower**4) < Q('3.6')
da = Q(2, 3)-Q('3.6')*pair_bias**3-Q(1, 16)
db = 2-6*Q('.75')*pair_bias-Q(1, 16)
cross = 1+3*Q('1.22')*pair_bias**2
assert da > 0 and da*db > cross**2

gradient_bound = pair_upper/(2*pair_lower)
curvature_bound = pair_upper/(2*pair_lower**2)
ell,beta = pair_upper/pair_lower,pair_bias/pair_lower
assert beta < 1 < beta+ell
gate_moment = (1-beta**2)/(2*ell)+(1-beta**4)/(4*ell)+2*(1-(1-beta)/ell)
assert 2*gate_moment/pair_lower*(1+2*(1+gradient_bound))+curvature_bound/(1+pair_lower) < 10
assert S/16 > 10*q
print("Exact rational constants for the q <= 1/200 comparison: PASS")
