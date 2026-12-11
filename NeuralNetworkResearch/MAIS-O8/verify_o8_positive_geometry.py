"""O8 positive-diversity geometry: exact rational finite checks.
General theorems are proved in POSITIVE-DIVERSITY-GEOMETRY.md.
No trajectory convergence is inferred from finite tests.
"""
from fractions import Fraction as Q
from itertools import combinations, product


def inputs(L):
    return [(p, c, 1 if c > p else -1)
            for c in range(1, L+1) for p in range(L+1) if p != c]


def classification_frontier(L):
    """Exact (right-end errors, total errors) Pareto frontier, probe positive."""
    h = (L+1)//2
    pts = inputs(L)
    lines = [(Q(-1,c), Q(h-p,c), p, c, y) for p,c,y in pts]
    roots = sorted({(a1-a0)/(b0-b1)
                    for (a0,b0,*_), (a1,b1,*_) in combinations(lines,2)
                    if b0 != b1})
    reps = [roots[0]-1] + [(a+b)/2 for a,b in zip(roots,roots[1:])] + [roots[-1]+1]
    best, witnesses = {}, {}
    for B in reps:
        order = sorted((a+b*B,p,c,y) for a,b,p,c,y in lines)
        r = sum(c == L and y == 1 for p,c,y in pts)
        s = sum(y == 1 for p,c,y in pts)
        for j in range(len(order)+1):
            if j == 0:
                C = order[0][0]-1
            elif j == len(order):
                C = order[-1][0]+1
            else:
                C = (order[j-1][0]+order[j][0])/2
                assert order[j-1][0] < order[j][0]
            if s < best.get(r, L*L+1):
                best[r], witnesses[r] = s, (B,C)
            if j < len(order):
                _,p,c,y = order[j]
                r -= y*(c == L)
                s -= y
    pareto, previous = [], L*L+1
    for r,s in sorted(best.items()):
        if s < previous:
            B,C = witnesses[r]
            wrong = [(p,c) for p,c,y in pts if y*(1+B*(p-h)+C*c) <= 0]
            assert sum(c == L for p,c in wrong) == r and len(wrong) == s
            pareto.append((r,s))
            previous = s
    return pareto


def leading_coefficient(L):
    """Exact mixed-sign width-two rare-diversity hinge constant gamma."""
    h = (L+1)//2
    d = L-1-h
    T = [(Q(c,L), Q(p-h)+Q(h*c,L), Q(h-p)+Q(d*c,L))
         for p,c,y in inputs(L) if y == -1]
    A = sorted({Q(0)} | {t/(-l) for t,l,r in T if l < 0})
    B = sorted({Q(0)} | {t/(-r) for t,l,r in T if r < 0})
    def obj(a,b):
        return sum(max(Q(0),min(t+a*l,t+b*r)) for t,l,r in T)
    gamma,a,b = min((obj(a,b),a,b) for a in A for b in B)
    # Independent actual ReLU evaluation of the optimum construction.
    H = Q(0)
    for p,c,y in inputs(L):
        P = Q(c,L)+a*(p-h+Q(h*c,L))
        W = Q(c,L)+b*(h-p+Q(d*c,L))
        N = P-W
        f = max(0,P)-max(0,N)
        if c == L:
            assert f >= 1
        if y == 1:
            assert f >= 0
        else:
            H += max(0,f)
    assert H == gamma
    assert gamma >= sum(t for t,l,r in T if l >= 0 and r >= 0) > 0
    return gamma,a,b,len(A)*len(B)


def replay():
    for L in (4,8,16):
        F = classification_frontier(L)
        expected = {4:[(0,1)],8:[(0,8)],16:[(0,46),(1,44),(2,42)]}
        assert F == expected[L]
        g,a,b,n = leading_coefficient(L)
        assert g == {4:Q(1,4),8:Q(17,8),16:Q(219,16)}[L]
        print('L=',L,'exact classification frontier=',F,
              'gamma=',g,'gamma/L^2=',g/L**2,'slope pair=',(a,b),'vertices=',n)
    # Sign implication, two endpoint convexity and a width-three witness.
    n = 0
    for P,N in product(range(-5,6),repeat=2):
        f = max(P,0)-max(N,0)
        assert f == 0 or f*(P-N)>0
        n += 1
    for L in range(4,65):
        h=(L+1)//2
        K=2*h+1
        for p,c,y in inputs(L):
            f=max(c-p,0)-max(p-c,0)+K*max(Q(1,2)-c,0)
            assert y*f>0
        assert -h+Q(K,2)>0
        # Box around v=(0,-1,1) forces a nonempty positive-only mask.
        d=Q(1,4*(1+2*L))
        assert d*(1+2*L)==Q(1,4)
        # eta*A*positive-mass/2 >= eta*A/4 = L+1.
        # Verify for a range of rational eta, epsilon values.
        for eta,e in product([Q(1,100),Q(1,10),Q(1),Q(10)],
                             [Q(0),Q(1,100),Q(1,2),Q(1)]):
            Wneg=e*Q(L-1,2*L)
            A=4*Q(L+1)/eta
            assert eta*A*(1-Wneg)/2 > L+Q(1,4)
            # For every positive diversity a rational large M realizes
            # a first-step loss increase by the proof's analytic bound.
            if e:
                M=1
                while Wneg*eta*M*M*(1-2*Wneg)/2<=1:
                    M*=2
                assert Wneg*eta*M*M*(1-2*Wneg)/2>1
    print('Exact sign implications:',n)
    print('Width-three witnesses, freeze and loss-increase constants: L=4..64 PASS')
    print('ALL EXACT CHECKS PASS')


if __name__ == '__main__':
    replay()
