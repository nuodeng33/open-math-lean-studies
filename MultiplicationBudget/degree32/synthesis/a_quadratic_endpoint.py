"""Weighted directions at the singular point of the last A line."""
from itertools import combinations
import sympy as sy
from a_quadratic_line import ke
from a_quadratic_quartic import solve,phys
from a_uniform_axis import v,eps as x,W,G,zz,o,sub


def exceptional(rows):
    # A second computation directly on t=0 (no Laurent reordering).
    from a_quadratic_regular import A
    from a_uniform_axis import V,r,delta,q
    S=v[20]
    # Slot 6 is the new normalized coordinate Z'.
    shift=v[6]+v[21]/2+(v[19]-v[21]**2/4)/2-v[33]*q/2
    wt={**phys,38:3,6:6,35:6}
    src=[sub(pp,{5:shift}) for pp in rows]
    vals,out,_=solve(src,wt,9,{34:zz},[[-o]])
    assert vals[0][3]==-q
    assert all(not any(out[i][:9]) for i in (1,2,3))
    a,b,c=[out[i][9] for i in (1,2,3)]
    P=c+4*b
    assert P.derivative(6)==2*S
    def reduce(z):
        return V.from_dict({mm:cc for mm,cc in z.to_dict().items() if not mm[35]*mm[38]})
    assert reduce(2*S*a-q*P)==2*S*A
    assert reduce(2*S*b-(S-q)*P)==S**2*delta/4
    # Direct q chart for rho'=q'*T.
    src=[]
    for pp in [rows[0],rows[1],rows[3],2*rows[4]+rows[3]]:
        dic={}
        for mm,cc in pp.to_dict().items():
            if mm[35]:continue
            k=sum(mm[j]*val for j,val in phys.items())
            h=mm[38]+mm[34]-1
            assert k+3*h>=0
            key=(*mm[:38],k+h,*mm[39:])
            dic[key]=dic.get(key,0)+cc
        src.append(V.from_dict(dic))
    _,out,_=solve(src,{38:1},10,{34:-o,5:zz},[[-o,-3*o],[zz,o]])
    assert not any(out[2][:8]) and not any(out[3][:10])
    aa=out[2][8]
    bb=out[3][10]
    assert len(aa)==115 and aa.subs({j:0 for j in phys})==715*q**8/8192
    assert not aa.derivative(13) and bb.derivative(13)==-4*q**10
    print("Independent t=0 replay: S7 unit, 115 terms and the slope -4 checked.")


def check():
    y=v[5]
    rows=[sub(pp,{1:-1-2*x+y,3:o+x}) for pp in ke[:7]]
    wt={**phys,0:2,5:4,35:12,38:3,34:5}
    init={2:zz,4:zz}
    off={**init,**{j:zz for j in wt}}
    mat=sy.Matrix([[sy.Rational(str(sub(pp.derivative(j),off))) for j in init] for pp in rows[:2]])
    assert mat==-2*sy.eye(2)
    vals,rr,_=solve(rows,wt,17,init,[[-o/2,zz],[zz,-o/2]])
    assert not any(vals[0][:3]) and not any(vals[1][:6])
    cs=[rr[2],[2*a+b for a,b in zip(rr[2],rr[3])],rr[4],rr[5],
        [a-2*b for a,b in zip(rr[6],rr[4])]]
    deg=[11,13,15,15,17]
    assert all(not any(ar[:h]) and ar[h] for ar,h in zip(cs,deg))
    X,Y,Q,R,S,D=sy.symbols("x y q r s d")
    def poly(pp):
        return sum(sy.Rational(str(c))*X**m[0]*Y**m[5]*Q**m[38]*R**m[34]*S**m[20]*D**m[35]
                   for m,c in pp.subs({j:0 for j in phys if j!=20}).to_dict().items())
    heads=[poly(ar[h]) for ar,h in zip(cs,deg)]
    assert [pp.subs({Q:0,S:0}) for pp in (heads[0],heads[1],heads[3])]==[
        -X**3*R-3*X*Y*R,3*X**2*Y*R+3*Y**2*R/2,-R**3/4+6*R*X**3*Y+6*R*X*Y**2]
    gb=sy.groebner([pp.subs({Q:1,S:0}) for pp in heads]+[R*D],
                   R,D,Y,X,order="grevlex",domain=sy.QQ)
    assert list(gb)==[1]
    odd={2,34,38,40,*range(8,21,2)}
    assert all(not pp.subs({j:0 for j in odd}) for i,pp in enumerate(rows) if i!=1)
    mat=sy.Matrix(heads).jacobian([Q,R,S]).subs({Q:0,R:0,S:0})
    for cut,want in [({X:1},[Y**2,D*Y,D**2]),({X:0,Y:1},[1]),({X:0,Y:0,D:1},[1])]:
        mm=mat.subs(cut)
        mins=[mm[list(idx),:].det() for idx in combinations(range(5),3)]
        assert list(sy.groebner(mins,Y,D,order="lex",domain=sy.QQ))==want
    assert mat.subs({X:1,Y:0,D:0})[0,:]==sy.Matrix([[-1,-1,0]])
    lead=mat[:2,:].subs({X:1,D:0})*sy.Matrix([1,R,0])
    assert lead.subs({R:-1,Y:0})==sy.zeros(2,1)
    assert lead.jacobian([R,Y]).subs({R:-1,Y:0}).det()==-1
    exceptional([ar[h].subs({0:1}) for ar,h in zip(cs,deg)])
    print("Orders 11,13,15,15,17. Four rational bases and both new pivots checked.")


if __name__=='__main__':
    check()
