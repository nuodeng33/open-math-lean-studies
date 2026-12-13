"""Final physical quartic for C and the Y6 norm."""
from c_sixth_linear import *
from c_mixed_vertical import U,V as rv
from c_mixed_vertical import ctx
from itertools import combinations

rows=[t3-U*t5-U*rv*t6,v0,-v1,i3-U*rv*i6-U*i5,r11,h]
# Turn ratio into coefficient, D=1. Alpha=A, omega=U, beta=B; leave v unshifted.
def shift(f):
    out={}
    for mm,cf in f.to_dict().items():
        assert mm[3]>=mm[4]
        key=(*mm[:2],0,mm[3]-mm[4],*mm[4:])
        out[key]=out.get(key,0)+cf
    args=list(ctx.gens())
    args[0]+=T/4
    args[1]+=Y/4
    args[3]+=T/8
    args[8]=T*Y/8-J/2
    return ctx.from_dict({m:v for m,v in out.items() if v}).compose(*args)
ss=[shift(f) for f in rows]

l0,l1,l2,l3=sp.symbols("A W H D")


def direction():
    # Every perturbation beyond the bilinear terms has at least
    # three odd factors, or extra small even factors.
    f=rows[0]-3*(chi-A*U*rv-B*U+2*U**2*rv)/2
    g=shift(f)
    # With b dominating v and y=o(b), the only relevant cubic has
    # no Y. In this check B=physical B - Y/4.
    pure=ctx.from_dict({mm:k for mm,k in g.to_dict().items()
         if not any(mm[j] for j in range(37) if j not in (1,4))})
    assert pure==-5*B**3/16-30*B**2*rv/16
    for m in (g-pure).monoms():
        even=m[0]+m[3]+m[6]+m[9]+sum(m[10::2])
        odds=m[1]+m[4]+m[7]+m[8]+sum(m[11::2])
        assert odds%2 and (odds>=3 or even>=2 or m[9] or any(m[10:]) or (m[8] and even))
    print("Weighted cubic obstruction verified.")


def remainder():
    expect=[
        -3*(2*l0+l2-4*l1)/4,
        (24*l0*s**2-120*l0*s+60*l0-3*l2*s**2+8*l2*s-3*l2+48*s*l1-40*l1+8*l3)/2,
        3*(2*l0*s**3-10*l0*s+4*l0+6*s*l3-5*l3),
        -(8*l0*s**3+12*l0*s**2-20*l0*s-2*l0+l2*s**3-9*l2*s**2+
          7*l2*s-l2+24*s**2*l1-8*s*l1+16*s*l3+4*l1-8*l3)/2,
        3*(-10*l0+l2+4*l1)/8,-l2/2]
    # Variables represent alpha*v, omega*v, H, v^3.
    dic={(1,0,0,1,0):l0,(0,0,1,1,0):l1,(0,0,0,0,1):l2,(0,0,0,3,0):l3}
    for i,f in enumerate(ss):
        expr=0
        top=[0,2,3,3,0,0][i]
        for m,k in f.to_dict().items():
            w=weight(m,(4,6,0,4,0,0))//2
            e=m[4]
            assert m[5]<=top
            if not any(m[6:8]+m[9:]) and (m[0],m[1],m[3],e,m[8]) in dic:
                expr+=sp.Rational(str(k))*s**m[5]*dic[(m[0],m[1],m[3],e,m[8])]
                continue
            if e==0:
                assert w>5 or (w==5 and (m[0] or m[3]) and (m[1] or m[7]))
            elif e==1:
                assert w>=4 and (not 1<=i<=3 or m[5]<top)
            elif e==2:
                assert w>=3 and m[5]<top
            else:
                assert w>=1 and m[5]<=top-2
        verify([expr],[expect[i]])
    # For the infinite constant the normalized I5 has leading
    # coefficient 4*beta. Every other term is O(v) before multiplying by 1/c.
    assert coef_local(shift(i5),3)==4*B
    for row in (i5,t5,i6,t6):
        assert row.degrees()[5]<=3
    assert shift(t5).subs({m:0 for m in range(37) if m!=4})==-3*rv/2
    print("Finite and projective leading matrices and all discarded monomials checked.")
    for last in expect[4:]:
        mat=sp.Matrix(expect[:4]+[last]).jacobian([l0,l1,l2,l3])
        minors=[mat[list(I),:].det() for I in combinations(range(5),4)]
        unit(minors,(s,))
    mat=sp.Matrix([[12,-sp.Rational(3,2),4],[6,0,18],[-4,-sp.Rational(1,2),-8]])
    assert mat.det()==132
    print("Both rank-four tests and the 3 by 3 determinant (132) checked.")


def coef_local(f,j):
    return ctx.from_dict({(*m[:5],0,*m[6:]):k for m,k in f.to_dict().items() if m[5]==j})


if __name__=="__main__":
    direction()
    remainder()
    from c_horizontal_complete import eliminate
    eliminate()
