"""Compute the universal Newton supports and certify the two toric boundary forms.

Requires python-flint. With --gfan PATH, also ask Gfan for the *integer*
mixed volume. --write-supports FILE saves the same exact support list.
No target parameter is specialized in the support computation.
"""
from argparse import ArgumentParser
from itertools import permutations
from json import loads
from pathlib import Path
import subprocess
from flint import fmpq_mpoly_ctx


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--gfan")
    parser.add_argument("--write-supports",type=Path)
    args=parser.parse_args()
    inds=[j for j in range(2,18) if j not in (3,5)]
    ctx=fmpq_mpoly_ctx.get(("X","p","S","v","t","l","G",*(f"P{j}" for j in inds)))
    X,p,S,v,t,l,G,*par=ctx.gens()
    n=len(ctx.gens())
    zero,one=ctx.constant(0),ctx.constant(1)
    Y=dict(zip(inds,par))
    Y.update({0:one,1:zero,3:2*l,5:3*l*G+Y[2]*l})
    A=G-X
    k=(Y[2]-3*A)/2
    chi=l*X
    h=chi-A*l+2*k*l
    v0=v+X*p/2
    s=S+A**2+3*v0
    T5=-2*l*v
    T6=p*S-(2*k-A)*v0
    def series(c2,c1,nmax):
        C={2:A,4:s,5:chi,6:c2,7:c1}
        q,W,T=[one],[one],[one]
        for j in range(1,nmax+1):
            q.append(Y[j]-sum((z*q[j-i] for i,z in C.items() if i<=j),zero))
            W.append((q[j]-sum((W[i]*W[j-i] for i in range(1,j)),zero))/2)
            if j<=9:
                T.append(W[j]-sum((z*T[j-i] for i,z in C.items() if i<=j),zero))
        return W,T
    _,T=series(zero,zero,7)
    c2=2*(T[6]-T6)/3
    c1=2*(T[7]-T5)/3
    W,T=series(c2,c1,17)
    assert (T[6],T[7])==(T6,T5)
    f=T[9]+A*T5-p*(c1-A*chi)+v0*(2*k*l-chi+3*l*p)
    polys=[f,W[13],h*(W[14]-t*T6/2)-2*v0**2*p**2*(l*p**2+T5),
           W[15]-t*T5/2,W[17]+l*W[14]-t*(T[9]+l*T6-f)/2]
    supports=[sorted({tuple(e[:5]) for e in row.to_dict()}) for row in polys]
    fmt="{"+",".join("{"+",".join("("+",".join(map(str,e))+")" for e in spt)+"}" for spt in supports)+"}"
    print("Universal support sizes:",[len(x) for x in supports])
    if args.write_supports:
        args.write_supports.write_text(fmt,encoding="ascii")
    if args.gfan:
        mv=subprocess.check_output([args.gfan,"_mixedvolume","--vectorinput","-j","1"],
                                   input=fmt,text=True)
        assert int(mv)==243
        print("Certified mixed volume:",int(mv))

    def toric(matrix):
        out=[]
        for row in polys:
            transformed={}
            for e,c in row.to_dict().items():
                powers=tuple(sum(a*b for a,b in zip(m,e[:5])) for m in matrix)
                transformed[powers+tuple(e[5:])]=c
            shifts=list(map(min,zip(*(e[:5] for e in transformed))))
            # Only transverse chart variables (specified by a negative
            # minimum) need clearing. Leave all torus units as originally written.
            shifts=[min(j,0) for j in shifts]
            out.append(ctx.from_dict({tuple(x-y for x,y in zip(e[:5],shifts))+e[5:]:c
                                      for e,c in transformed.items()}))
        return out

    # First chart: (u=1/p, x=Xp, b=pS, v, t). Keep r=v+x/2.
    ray=toric(((1,-1,1,0,0),(1,0,0,0,0),(0,0,1,0,0),
               (0,0,0,1,0),(0,0,0,0,1)))
    gs=list(ctx.gens())
    gs[3]=v-p/2
    ray=[f.compose(*gs) for f in ray]
    def eval_at(fs,values):
        gs=list(ctx.gens())
        for i,val in values.items():
            gs[i]=val
        return [f.compose(*gs) for f in fs]
    rface=eval_at(ray,{0:zero})
    assert rface[2]==-2*l*v**2
    assert rface[4]==t*rface[0]/2
    tail=(ray[4]-t*ray[0]/2)/X
    rface=eval_at(rface,{3:zero})
    # After r=0 three rows solve x,b,t in sequence.
    for i,j in [(0,1),(1,2),(3,4)]:
        assert rface[i].degrees()[j]==1
    assert all(not any(rface[i].degrees()[j] for j in js) for i,js in
               [(0,[2,4]),(1,[4])])
    assert tail.derivative(n-1)==one/2   # independent P17 = Y15
    print("Ray: a double equation r^2; transverse target P17 has slope 1/2.")

    # Second chart: (alpha=p,beta=1/S,X,V=v/p,T=t*p/S^3).
    cone=toric(((0,1,0,1,-1),(0,0,-1,0,-3),(1,0,0,0,0),
                (0,0,0,1,0),(0,0,0,0,1)))
    f0=eval_at(cone,{0:zero,1:zero,2:(4*G-Y[2])/5})
    assert not any(f0[:3])
    uv=tuple(f.to_dict() for f in f0[3:])
    assert {tuple(e[:5]) for e in uv[0]}=={(0,0,0,0,0),(0,0,0,1,1)}
    assert {tuple(e[:5]) for e in uv[1]}<={
        (0,0,0,0,0),(0,0,0,0,1),(0,0,0,1,1)}
    print("Cone: h=0 kills three faces; UV and then T are recovered linearly.")

    # Nonvanishing of all triangular pivots and the actual transverse
    # determinant, via one exact base-field specialization.
    doc=loads(Path(__file__).with_name("five-third-rur.json").read_text())
    F=doc["prime"];head=list(reversed(doc["head"]))
    lv=head[3]*pow(2,-1,F)%F
    gv=(head[5]-head[2]*lv)*pow(3*lv,-1,F)%F
    params=[lv,gv]+[head[j] for j in inds]
    def modular(poly,variables):
        values=variables+params
        return sum(int(c.numerator)*pow(int(c.denominator),-1,F)*
                   product_powers(values,e,F) for e,c in poly.to_dict().items())%F
    def root_linear(poly,position,values):
        v0=values[:];v1=values[:]
        v0[position]=0;v1[position]=1
        c=modular(poly,v0);b=(modular(poly,v1)-c)%F
        assert b
        return -c*pow(b,-1,F)%F
    x=[0]*5
    for i,j in [(0,1),(1,2),(3,4)]:
        x[j]=root_linear(rface[i],j,x)
    assert x[1] and x[2] and x[4] and (-x[1]*pow(2,-1,F))%F
    assert all(modular(f,x)==0 for f in rface) and modular(tail,x)
    y=[0,0,(4*gv-head[2])*pow(5,-1,F)%F,0,1]
    assert y[2]
    pair=root_linear(f0[3],3,y)
    def last_at(j):
        z=y[:]
        z[4]=j
        z[3]=pair*pow(j,-1,F)%F
        return modular(f0[4],z)
    m=(last_at(2)-last_at(1))%F
    assert m and pair
    y[4]=(1-last_at(1)*pow(m,-1,F))%F
    y[3]=pair*pow(y[4],-1,F)%F
    assert all(modular(f,y)==0 for f in cone)
    matrix=[[modular(f.derivative(j),y) for j in range(5)] for f in cone]
    det=sum((-1)**sum(i>j for k,i in enumerate(sigma) for j in sigma[k+1:])*
            product_powers([matrix[k][i] for k,i in enumerate(sigma)],[1]*5,F)
            for sigma in permutations(range(5)))%F
    assert det
    print("Two boundary witnesses in the supplied finite field:",x,y,"second Jacobian",det)


def product_powers(values,exponents,p):
    out=1
    for x,n in zip(values,exponents):
        if n:
            out=out*pow(x,n,p)%p
    return out


if __name__=="__main__":
    main()
