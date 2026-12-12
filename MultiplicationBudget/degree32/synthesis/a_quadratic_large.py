"""Quadratic quartic head, physical K pole, the K^(3/2) scale."""
from a_uniform_axis import E,sub,v,eps,U,W,L,G,p,J,q,o,zz,lowest
from functools import reduce
from itertools import combinations
import sympy as sy


def linearize(pp):
    vv=sub(pp,{6:o,35:o,**{jj:eps**3*v[jj] for jj in range(22,35)}})
    return sub(vv,{5:(v[20]-q)/4,18:J+3*v[20]*v[21]/4})


rows=[linearize(pp) for pp in E]
combo=G*rows[3]+2*rows[4]+rows[5]
wt1={0:1,1:1,2:1,3:1}
wt2={2:1,38:1,40:1}
wt2.update({jj:23-jj for jj in range(7,22)})
wt2.update({jj:51-jj for jj in range(22,35)})
wt2[2]=wt2[38]=wt2[40]=3


def head(pp):
    # Keep W, q and J with U or L, and epsilon times S13 only.
    ans={}
    for mm,c in pp.to_dict().items():
        if mm[2] or mm[38] or mm[40]:
            if mm[2] or mm[0]+mm[1]+mm[3]:
                if sum(mm[:4])==1 and sum(mm[7:])==0 and mm[2]:
                    ans[mm]=c
                if sum(mm[:4])==1 and sum(mm[7:])==1 and mm[1]+mm[3]:
                    ans[mm]=c
                continue
            raise AssertionError(mm)
        assert mm[0] and sum(mm[j]*k for j,k in wt2.items())>=3
        if sum(mm[:4])==1 and sum(mm[7:])==mm[20]==1:
            ans[mm]=c
    return pp.context().from_dict(ans)


def check():
    # Check no pure W term in row 1 and no other terms in row 0.
    assert rows[0].degrees()[4]==0 and rows[1].degrees()[4]==1
    assert not rows[0].subs({0:0,1:0,38:0,40:0})
    assert not rows[0].subs({0:0,2:0,38:0,40:0})
    assert not rows[1].subs({0:0,1:0,3:0})
    for mm in rows[0].monoms():
        if mm[38]+mm[40] or mm[1]*mm[2]:
            continue
        assert mm[0] and sum(mm[j]*k for j,k in wt2.items())>=3
    cut={0:0,1:0,3:0,38:0,40:0,**{j:0 for j in range(7,35)}}
    assert rows[2].subs(cut)==(2*G-1)*W and rows[3].subs(cut)==3*W
    zero_data={j:0 for j in range(7,35)}
    assert rows[0].subs({**zero_data,0:0,1:0,2:0,3:0})==(3*q-J)/4
    assert lowest(rows[1],wt1)[1].subs({**zero_data,38:0,40:0})==5*eps/2+2*U*G-U-3*L
    for ii in (2,3,4,5,6):
        assert rows[ii].degrees()[4]<=(1 if ii in (2,3) else 2)
    assert combo.degrees()[4]==1
    assert head(combo).derivative(4)==-9*eps*v[20]/4-9*U*q/4+9*W-12*L*q+2*L*J
    assert head(rows[2]).derivative(4)==2*W
    assert head(rows[3]).derivative(4)==-eps*v[20]-6*L*q+2*L*J
    x,Z,Y,Q=sy.symbols("x Z Y Q")
    def evaluate(pp):
        return sum(sy.Rational(str(c))*x**mm[4]*Y**mm[2]*Z**mm[0]*Q**(mm[1]+mm[3])*
                   ((2*x-1)/3)**mm[3]*3**mm[40] for mm,c in pp.to_dict().items())
    vals=[sy.expand(evaluate(head(pp))) for pp in rows[2:7]]
    B=(2*x-1)*Q/3
    assert vals==[sy.expand(t0) for t0 in (
        3*B/4+(2*x-1)*Y+3*Z/8,
        -6*B-3*Q/4-x*Z+3*Y-5*Z/4,
        (x**2-x+sy.S(1)/8)*Q+(4*x**2+2*x-sy.S(1)/2)*Y+(x**2/2-x/2+sy.S(1)/16)*Z,
        (-2*x**2+x/2)*(Q+4*Y),
        (-2*x**2+x/2-sy.S(1)/4)*Q+(-8*x**2+2*x)*Y+(4*x**2-x)*Z)]
    mat=sy.Matrix(vals).jacobian([Z,Y,Q])
    assert reduce(sy.gcd,[mat[list(j),:].det() for j in combinations(range(5),3)])==1
    print("Quadratic head: five-row linear rank and the polar cancellation verified.")


if __name__=="__main__":
    check()
