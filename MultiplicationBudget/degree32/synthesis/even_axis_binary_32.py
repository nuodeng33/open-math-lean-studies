"""A complete obstruction to odd ramification at the indicated weight-32 cell."""
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
from even_axis_native import build


WEIGHT=(-7,-6,-3,-3,-9,2,-3,-7,-2,-6)


def normalized_rows(weight=WEIGHT):
    # Reconstruct the original equations by the diagonal substitution over Q.
    original,rows=build(None)
    x=list(original.gens())
    x[11]=rows[6].subs({11:0})
    x[7]=rows[7].compose(*x).subs({7:0})/2
    indices=(0,1,2,3,4,5,6,8,9,10)
    ring=fmpz_mpoly_ctx.get(("J","C","B","a","T","E","L","H","S","K"))
    out=[]
    for i in (0,8,1,2,3,4,5,9,10,11):
        data={}
        for mon,coef in rows[i].compose(*x).to_dict().items():
            assert mon[7]==mon[11]==0
            powers=tuple(int(mon[j]) for j in indices)
            den=int(coef.denominator);num=int(coef.numerator)
            assert den&(den-1)==0
            twopart=abs(num)&-abs(num)
            cost=(twopart.bit_length()-den.bit_length()+sum(n*z for n,z in zip(powers,weight)))
            data[powers]=(cost,num//twopart)
        lowest=min(w for w,_ in data.values())
        out.append(ring.from_dict({m:u*2**(w-lowest) for m,(w,u) in data.items()}))
    return ring,out


def main():
    Z,native=normalized_rows()
    F=nmod_mpoly_ctx.get(Z.names(),2)
    def red(poly,order=0):
        data=poly.to_dict()
        assert all(int(v)%(2**order)==0 for v in data.values())
        return F.from_dict({e:int(v)//2**order%2 for e,v in data.items()})
    v,c,b,a,t,e,l,g,s,k=X=F.gens()
    alpha=1+e
    f=list(map(red,native))
    assert f[0]==(v+c)*(c+a**2)**2
    assert f[5]==(g+c*alpha)*(c+a**2)**2 and f[6]==(g+v*alpha)*(c+a**2)**2
    first=list(X);first[0]=c;first[7]=c*alpha
    assert f[3].compose(*first)==(l+(a+1)*alpha)*(c+a**2)**2
    assert f[4].compose(*first)==(l+b*alpha)*(c+a**2)**2
    check=list(X);check[2]=a+1
    assert f[7].compose(*check)==a**2
    first=list(X);first[1]=a*a
    assert f[2].compose(*first)==(g+a**2*alpha)*(v+a**2)
    first[7]=a*a*alpha
    assert f[3].compose(*first)==alpha*(v+a**2)**2
    first=list(X);first[0]=first[1]=a*a
    assert f[1].compose(*first)==(k+a*a)*(b+a+1)
    # All subsequent steps are substitutions in Z, retaining the actual signs.
    j,c,b,a,t,e,l,h,s,k=Z.gens()
    alpha=1+e
    x=[j+a*a+c,a*a+c,b+a+1,a,t+a**3,e,l+(a+1)*alpha,h+alpha*(a*a+c),s+a+1,k+a*a]
    p=[r.compose(*x) for r in native]
    J,C,B,A,T,E,L,H,S,K=F.gens()
    al=E+1
    heads=list(map(red,p))
    assert heads[7]==B*L+A*A and heads[1]==J*S+B*K
    assert heads[3]==al*J**2+C**2*L+C*A*H+T*H
    assert heads[0]==J*C**2 and heads[5]==H*C**2
    Q0=(p[0]-j*c*c)//2;Q5=(p[5]-h*c*c)//2
    u={0:0,7:0}
    zero={0:0,1:0,7:0,9:0}
    assert red(Q5).subs({0:0,1:0,9:0})==A**4*H
    assert red(Q0.subs(u))==A*(B+1)*C**2
    assert red(Q5.subs(u))==A*(al+L)*C**2
    block=[[red(p.derivative(i)).subs(zero) for i in (0,7)] for p in (Q0,Q5)]
    assert block==[[A**4,F.constant(0)],[F.constant(0),A**4]]
    # Substitute the now-proven O(2) shifts. Leave C free until its square
    # has been bounded; the two exact remainder ideal containments are key.
    xx=list(Z.gens());xx[0]=2*j;xx[7]=2*h;xx[9]=2*k
    f5=p[5].compose(*xx)
    base=f5.subs({1:0})
    assert red(base,2)==A**4*(H+A*(al+L))
    assert not (red(f5-base,1)%C**2)
    f3=p[3].compose(*xx)
    base=f3.subs({1:0})
    assert red(base,1)==A**4*L+T*(A*(al+L)+H)
    assert not (red(f3-base)%C**2)
    print("Weight 32: all torus centres force C,J,K,H small and B*L=a².")
    print("Two native rows give J,H=O(2); the last fourth and second divisions contradict a⁴L nonzero.")


if __name__=="__main__":
    main()
