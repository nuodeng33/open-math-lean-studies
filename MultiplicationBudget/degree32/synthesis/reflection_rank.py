"""Exact rank-drop certificates on the ordered B reflection chart.

All symbolic pivots are over QQ. Only the final Macaulay matrix is
reduced modulo 101. No root search or random choice is used.
"""
from sympy import Poly, symbols, expand
from flint import nmod_mat

z, u = symbols("z u")
A, B, C1, C0, K, M, N, I, J, L = symbols("A B C1 C0 K M N I J L")
a, p, q, b, r, s, t, g = symbols("a p q b r s t g")
m, h, j, y, w, f, x, o, rho, lam = symbols("m h j y w f x o rho lam")

C = z**4 + A*z**3 + B*z**2 + C1*z + C0
D = z**6 + K*z**5 + M*z**4 + N*z**3 + I*z**2 + J*z + L
E = D + a*C + p*z**2 + q*z
V = b*C + r*z**2 + s*z + t
c = -2*m*z**2 + h*z + j
d = m*z**4 + (h + (5*A-2*K)*m)*z**3 + y*z**2 + w*z + f
e = d + a*c + x

# Multiply the three factors with odd parts scaled by an extra variable l.
# Square of l X is lam*z. The constant terms in R have no odd derivative.
odd = c*D*E + C*d*E + C*D*e + (b*c+o)*D + V*d + g*c + rho + lam*z*c*d*e
raw = Poly(odd, z)
assert raw.degree() == 13
rows = [raw.nth(i) for i in range(14)]
pivot_head = [(13,h,3),(12,j,1),(11,w,2),(10,x,1)]
pivot_four = pivot_head + [(9,q,-1),(8,b,-1),(6,r,1),(5,s,1),(4,t,1),(2,g,-2),(0,rho,1)]
pivot_two = pivot_head + [(9,N,-2),(8,p,-1),(7,q,-1),(6,o,1),(4,r,1),(3,s,1),(2,t,1),(0,rho,1)]
pivot_zero = pivot_head + [(8,a,1),(6,o,1),(5,q,1),(4,b,1),(2,r,1),(1,s,1),(0,rho,1)]


def recover(pivots, init, checks):
    solved = dict(init)
    for i, var, slope in pivots:
        v = expand(rows[i].xreplace(solved))
        assert v.diff(var) == slope, (i, var, v.diff(var))
        solved[var] = expand(var-v/slope)
    for var in solved:
        assert not set(getattr(solved[var], 'free_symbols', ())).intersection(solved), var
    return [expand(rows[i].xreplace(solved)) for i in checks]


def monomials(n):
    return [(i,k,n-i-k) for i in range(n+1) for k in range(n+1-i)]


def certify_slice():
    fixed = {m:1, lam:0, B:2*u**2, C1:3*u**3, C0:5*u**4, M:7*u**2+K**2,
             N:11*u**3+A**3+K**3, I:13*u**4, J:17*u**5, L:19*u**6+K**6,
             a:23*u**2+K**2, p:29*u**4+A**4, y:31*u**2, f:37*u**4, o:41*u**8+A**8}
    # Form only the necessary pivot rows; rho never enters a positive row.
    polys = recover(pivot_four[:-1], fixed, [7,3,1])
    P = 101
    idx = {v:i for i,v in enumerate(monomials(29))}
    mat = []
    for deg, value in zip((7,11,13), polys):
        coeffs = Poly(value,A,K,u,domain="QQ").as_dict()
        assert {sum(ex) for ex in coeffs} == {deg}
        terms = [(ex,int(c.p)*pow(int(c.q),-1,P) % P) for ex,c in coeffs.items()]
        for shift in monomials(29-deg):
            row = [0]*len(idx)
            for ex,cij in terms:
                row[idx[tuple(e+n for e,n in zip(ex,shift))]] = cij
            mat.append(row)
    assert len(idx)==465 and len(mat)==619
    assert nmod_mat(mat,P).rank()==465
    print("Degree 29 Macaulay map: 619 rows, rank 465 modulo 101. No projective slice zero.")


def check_pivots():
    # Check every slope before any unnecessary expansion of later variables.
    # A later pivot never occurs in an earlier row, even with lam nonzero.
    for init, pivots in (({m:1},pivot_four),({m:0,y:1},pivot_two),
                          ({m:0,y:0,f:1},pivot_zero)):
        chosen = dict(init)
        for i,var,slope in pivots:
            value = expand(rows[i].xreplace(chosen))
            assert value.diff(var)==slope, (i,var)
            # Substitution of the first head is needed e.g. for the q slope.
            if i>=10:
                chosen[var] = expand(var-value/slope)
            else:
                assert not value.free_symbols.intersection({v for n,v,_ in pivots if n<i})
    five, = recover(pivot_two[:8],{m:0,y:1},[5])
    assert expand(five.diff(J).subs(lam,0) - (2*A**2-2*A*K-2*B+2*M-a-2*f))==0
    nine,seven,three = recover(pivot_zero,{m:0,y:0,f:1},[9,7,3])
    H = A**3-A**2*K-2*A*B+A*M+B*K+C1-N
    assert nine==seven==0 and expand(three-p*H)==0
    # For zero top three slots the four leading equations kill h,j,w,x.
    assert all(expand(rows[i].subs({m:0,y:0,f:0,h:0,j:0,w:0,x:0}))==0
               for i in range(7,14))
    print("All triangular slopes checked over QQ, including the cubic term. Constant chart: p H = 0.")


if __name__=="__main__":
    check_pivots()
    certify_slice()
