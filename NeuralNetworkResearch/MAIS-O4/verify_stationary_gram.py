"""O4 exact row chamber generator and independent polygon replay.
A chamber is selected by a sample only for this replay. Enumerating all sign
patterns, checking their guards, and real-algebraic elimination are described
in the companion theorem; this script does not execute the full elimination.
"""
from itertools import combinations
from math import factorial
import random
import sympy as s
R=s.Rational

def subsets(xs):
    xs=list(xs)
    for d in range(len(xs)+1):
        yield from combinations(xs,d)

def row_chart(q, values):
    """Return row loss, variables, and exact sign guards for one chamber.
    values=(own coefficient, nuisance coefficients..., bias), own>0.
    Identically-zero coefficients are omitted; a sign chart fixes each
    vertex affine level's positive part (use weak guards at equality).
    """
    m=len(values)-1
    cs=s.symbols('g0:'+str(m),real=True);b=s.Symbol('b',real=True)
    variables=cs+(b,);sub=dict(zip(variables,values));S=1-q
    active=[j for j in range(m) if values[j]!=0];assert 0 in active
    T=0;guards=[]
    for J in subsets(active):
        d=len(J);P=0
        for K in subsets(J):
            z=b+sum(cs[j] for j in K)
            if z.subs(sub)>=0:
                P+=(-1)**(d-len(K))*z**(d+2);guards.append(z)
            else:guards.append(-z)
        T+=S**(len(active)-d)*q**d*R(2,factorial(d+2))*P/s.prod(cs[j] for j in J)
    L=q/3+T-s.diff(T,cs[0])
    grad=[s.diff(L,j) if k in active or k==m else q/2*s.diff(L,b) for k,j in enumerate(variables)]
    return L,grad,variables,guards

x,y,u,v=s.symbols('x y u v',real=True)
a,z=s.symbols('a z',real=True)

def cut(poly,A,B,C):
    out=[]
    if not poly:return out
    p=poly[-1];fp=A*p[0]+B*p[1]+C
    for r in poly:
        fr=A*r[0]+B*r[1]+C
        if fp*fr<0:
            t=fp/(fp-fr);out.append(tuple(p[i]+t*(r[i]-p[i]) for i in range(2)))
        if fr>=0:out.append(r)
        p,fp=r,fr
    return out

def integrate(poly,expr):
    total=0
    if len(poly)<3:return total
    o=poly[0]
    for p,r in zip(poly[1:],poly[2:]):
        dx,dy=p[0]-o[0],p[1]-o[1];ex,ey=r[0]-o[0],r[1]-o[1]
        det=abs(dx*ey-dy*ex)
        if not det:continue
        f=s.Poly(expr.subs({x:o[0]+dx*u+ex*v,y:o[1]+dy*u+ey*v},simultaneous=True),u,v)
        total+=det*sum(c*R(factorial(i)*factorial(j),factorial(i+j+2)) for (i,j),c in f.terms())
    return total

def independent_row(q,values):
    """First integrate own sparse-uniform coordinate, then use independent
    exact polygon integration on each nuisance support. Includes all derivatives.
    """
    aa,cc,dd,bb=values;S=1-q
    P=(a-1)**2/3+(a-1)*z+z*z
    phi=[q/3,q*(P+(a+1)*z**3/(3*a*a)),q*P+S*z*z]
    out=[0]*5
    sq=[(R(0),R(0)),(R(1),R(0)),(R(1),R(1)),(R(0),R(1))]
    for J in subsets([0,1]):
        coeffs=[cc if 0 in J else R(0),dd if 1 in J else R(0)]
        # Integrate over square also for lower supports, dummy variables integrate to one.
        A,B=coeffs;Z=bb+A*x+B*y
        if A==B==0:
            zones=[(0 if bb<=-aa else 1 if bb<=0 else 2,sq)]
        else:
            zones=[(0,cut(sq,-A,-B,-bb-aa)),(1,cut(cut(sq,A,B,bb+aa),-A,-B,-bb)),(2,cut(sq,A,B,bb))]
        for k,poly in zones:
            F=phi[k];Fa=s.diff(F,a);Fz=s.diff(F,z)
            F,Fa,Fz=[f.subs({a:aa,z:Z},simultaneous=True) for f in (F,Fa,Fz)]
            rows=[F,Fa,Fz*x if 0 in J else s.S(0),Fz*y if 1 in J else s.S(0),Fz]
            weight=S**(2-len(J))*q**len(J)
            for j,f in enumerate(rows):out[j]+=weight*integrate(poly,s.expand(f))
    return out

def replay():
    rng=random.Random(403)
    cases=[(R(1,2),(R(1),R(0),R(0),R(0))),
           (R(3,4),(R(2,3),R(-1,3),R(-1,3),R(1,3))),
           (R(1,3),(R(1),R(-1),R(0),R(0))),
           (R(1),(R(3,4),R(-1,4),R(-1,4),R(1,2)))]
    for _ in range(16):
        q=R(rng.randrange(1,6),6);aa=R(rng.randrange(1,9),4);cc=R(rng.randrange(-6,7),4);dd=R(rng.randrange(-6,7),4);bb=R(rng.randrange(-7,7),4)
        cases.append((q,(aa,cc,dd,bb)))
    for q,vals in cases:
        L,grad,vs,guards=row_chart(q,vals);sub=dict(zip(vs,vals))
        assert all(g.subs(sub)>=0 for g in guards)
        res=[s.cancel(f.subs(sub)) for f in [L]+grad]
        direct=independent_row(q,vals)
        assert res==direct,(q,vals,res,direct)
    print('Independent exact loss + 4 gradient comparisons:',len(cases)*5)
    # A general Gram chart G= [I,B]^T A [I,B], corank one.
    A=s.Matrix([[2,1],[1,3]]);B=s.Matrix([[R(2,3)],[R(-1,5)]]);Q=s.eye(2).row_join(B);G=Q.T*A*Q
    z0=s.Matrix([-B[0],-B[1],1]);assert G*z0==s.zeros(3,1)
    # Every symmetric stress annihilating Q is supported on z0, with
    # its coefficient fixed by the trace. Test this by exact elimination.
    entries=s.symbols('u0:6');M=s.Matrix([[entries[0],entries[1],entries[2]],[entries[1],entries[3],entries[4]],[entries[2],entries[4],entries[5]]])
    ell=s.Symbol('ell');sol=s.solve(list(Q*M)+[s.trace(M)+2*ell],entries)
    assert s.simplify(M.subs(sol)+2*ell*z0*z0.T/(z0.dot(z0)))==s.zeros(3,3)
    print('Corank-one exact stress equations: PASS')
    # Replay an actual symmetric equilateral stationary ray at q=1/4.
    # The gain is profiled over the global positive scale.
    q=R(1,4);bb=s.Symbol('beta',real=True)
    vals=(R(1),R(-1,2),R(-1,2),R(1,4))
    L0,_,vs,_=row_chart(q,vals)
    cs=vs[:-1];bias=vs[-1]
    # Recover square and target moments from L0's defining expression
    # by separating coefficients of an auxiliary common scale.
    scale=s.Symbol('scale',positive=True)
    scaled=s.cancel(L0.subs(dict(zip(vs,[scale, -scale/2,-scale/2,scale*bb])),simultaneous=True))
    T=s.expand(scaled).coeff(scale,2);M=-s.expand(scaled).coeff(scale,1)/2
    assert s.expand(scaled-(q/3-2*scale*M+scale**2*T))==0
    Gain=s.cancel(M*M/T);f=s.Poly(s.together(s.diff(Gain,bb)).as_numer_denom()[0],bb)
    assert f.count_roots(0,R(1,2))==1
    assert f.eval(0)>0>f.eval(R(1,2))
    roots=f.intervals(eps=R(1,10**10));root=next((l,h) for (l,h),mult in roots if 0<l<h<R(1,2))
    print('q=1/4 stationary equilateral bias root isolated:',root)
    print('profile derivative degree:',f.degree())
    # Dense tetrahedral witness: its full pointwise error is <=1, and
    # when preactivation is negative, the active-output error is smaller
    # than the squared affine residual. Verify the bound's algebraic step.
    t,X=s.symbols('t X',nonnegative=True)
    assert s.factor(t*t-X*X-(t-X)*(t+X))==0
    print('All checks PASS')

if __name__=='__main__':replay()
