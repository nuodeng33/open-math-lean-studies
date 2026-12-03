"""Auxiliary smooth equations at the two neighbouring integral positions."""
from flint import nmod_mpoly_ctx
import even_axis_binary_32 as small
from math import comb


def native_system(delta,reciprocal=False):
    Z,orig=small.normalized_rows((-7,-6,-3,-3,-9-delta,2,-3,-7,-2,-6))
    if reciprocal:
        assert delta==2
        # T may have an arbitrary pole; clear each individual degree in T.
        swapped=[]
        for p in orig:
            degree=p.degrees()[4]
            assert degree in (0,1)
            swapped.append(Z.from_dict({m[:4]+(degree-m[4],)+m[5:]:v
                                        for m,v in p.to_dict().items()}))
        orig=swapped
    j,c,b,a,t,e,l,h,s,k=Z.gens(); alpha=1+e
    x=[j+c+a*a,c+a*a,b+a+1,a,t,e,l+(a+1)*alpha,h+alpha*(c+a*a),s+a+1,k+a*a]
    f=[z.compose(*x) for z in orig]
    new=list(Z.gens())
    for i in (0,1,7,9)+((8,) if delta==3 else ()):new[i]=2*new[i]
    ff=[]
    for z in f:
        q=z.compose(*new)
        deg=q.degrees()[6]
        pol=Z.constant(0)
        for m,val in q.to_dict().items():
            mm=list(m);power=mm[6];mm[6]=0;mm[2]+=deg-power
            pol+=Z.from_dict({tuple(mm):val})*(a*a+2*l*b)**power
        assert all(int(z)%2==0 for z in pol.to_dict().values())
        ff.append(pol//2)
    return Z,orig,f,ff


class Laurent:
    def __init__(self,mod):
        self.ring=nmod_mpoly_ctx.get(('a','b','t','q','ib','it','iq'),mod)
        self.mod=mod
    def reduce(self,p):
        out={}
        for m,c in p.to_dict().items():
            mo=list(m)
            for i in (1,2,3):
                n=min(mo[i],mo[i+3]);mo[i]-=n;mo[i+3]-=n
            k=tuple(mo);out[k]=(out.get(k,0)+int(c))%self.mod
        return self.ring.from_dict(out)
    def eval(self,p,x):
        powers={}
        res=self.ring.constant(0)
        for m,c in p.to_dict().items():
            z=self.ring.constant(int(c)%self.mod)
            for i,n in enumerate(m):
                if n and z:
                    if (i,n) not in powers:powers[i,n]=self.reduce(x[i]**n)
                    z=self.reduce(z*powers[i,n])
            res+=z
        return self.reduce(res)
    def bit(self,p,j):
        # This operation is only used on a polynomial exactly divisible by 2^j.
        assert all(int(c)%2**j==0 for c in p.to_dict().values())
        return self.ring.from_dict({m:(int(c)//2**j)%2 for m,c in p.to_dict().items()})


def first_lift(delta,depth,reciprocal=False):
    Z,original,f,ff=native_system(delta,reciprocal)
    L=Laurent(2**(depth+1))
    a,b,t,q,ib,it,iq=L.ring.gens();zero=L.ring.constant(0)
    x=[zero,zero,b,a,t,q-1,zero,zero,zero,zero]
    # unit leading triangular pivots and inverse monomials
    tunit=L.ring.constant(1) if reciprocal else it
    piv=[(2,8,ib*tunit),(3,7,ib*tunit),(4,0,ib*tunit*iq),(0,1,ib*tunit),(1,9,ib),(7,6,ib**2)]
    F=nmod_mpoly_ctx.get(Z.names(),2)
    rows=[F.from_dict({m:int(v)%2 for m,v in pol.to_dict().items()}) for pol in ff]
    V,C,B,A,T,E,M,H,S,K=F.gens()
    tunit=F.constant(1) if reciprocal else T
    coeffs=[B*tunit,B*tunit,(1+E)*B*tunit,B*tunit,B,B**2]
    for ix,(n,i,_) in enumerate(piv):
        assert rows[n].degrees()[i]==1 and rows[n].derivative(i)==coeffs[ix]
        assert all(rows[n].degrees()[j]<=0 for _,j,_ in piv[ix+1:])
    for j in range(depth):
        for n,i,iv in piv:
            val=L.bit(L.eval(ff[n],x),j)
            x[i]+=2**j*L.bit(L.reduce(val*iv),0)
        assert all(not L.bit(L.eval(ff[n],x),j) for n,_,_ in piv)
    return L,x,[L.eval(ff[i],x) for i in (5,6,8,9)]

def expanded(poly,modulus):
    # b=a+x, x²=2z, with a,t,q units. Generalized binomial terms
    # for negative exponents terminate exactly modulo the stated modulus.
    ring=nmod_mpoly_ctx.get(('a','t','q','z','x','ia','it','iq'),modulus)
    depth=modulus.bit_length()-1
    assert 2**depth==modulus
    out={}
    for mon,co in poly.to_dict().items():
        i,j,k,l,ib,it,iq=map(int,mon)
        j-=ib;k-=it;l-=iq
        for n in range(2*depth):
            if j>=0 and n>j:
                break
            coeff=comb(j,n) if j>=0 else (-1)**n*comb(n-j-1,n)
            a=i+j-n
            e=(max(0,a),max(0,k),max(0,l),n//2,n%2,max(0,-a),max(0,-k),max(0,-l))
            out[e]=(out.get(e,0)+int(co)*coeff*2**(n//2))%modulus
    return ring.from_dict(out)


def main():
    for delta in (2,3):
        Z,orig,rows,_=native_system(delta)
        F=nmod_mpoly_ctx.get(Z.names(),2)
        J,C,B,A,T,E,L,H,S,K=F.gens()
        heads=[F.from_dict({m:int(c)%2 for m,c in row.to_dict().items()}) for row in rows]
        assert heads[3]==T*H and heads[4]==T*((1+E)*J+H)
        assert heads[7]==B*L+A*A
        assert heads[0].subs({0:0})==T*B*C
        assert heads[1]==J*S+B*K
        if delta==3:
            assert heads[2]==J*H+T*S
        terms,_,r=first_lift(delta,4)
        a,b,t,*_=terms.ring.gens()
        assert terms.bit(r[1]-r[0],1)==terms.bit(a*a*t*(a+b)**2,0)
        row=expanded(terms.reduce(r[3]-r[2]),terms.mod)
        assert all(int(co)%8==0 for co in row.to_dict().values())
        corner=row.subs({3:0,4:0})
        decoded={m:int(co)//8%2 for m,co in corner.to_dict().items() if int(co)//8%2}
        assert decoded=={(j,0,0,0,0,0,0,0):1 for j in (2,3,4)}
        print("Delta",delta,": six unit pivots; after (B-a)^2=2z, (R9-R8)/8 gives a²(a²+a+1).")

    # Extend the delta=2 model through T=infinity, by replacing T by 1/z
    # separately in every native row before any smooth reduction.
    Z,orig,rows,_=native_system(2,reciprocal=True)
    F=nmod_mpoly_ctx.get(Z.names(),2)
    J,C,B,A,T,E,L,H,S,K=F.gens()
    heads=[F.from_dict({m:int(z)%2 for m,z in row.to_dict().items()}) for row in rows]
    assert heads[3]==H and heads[4]==(E+1)*J+H
    assert heads[7]==B*L+A*A and heads[0].subs({0:0})==B*C
    assert heads[1]==J*S+B*K
    terms,x,r=first_lift(2,4,reciprocal=True)
    assert all(not any(m[5] for m in f.to_dict()) for f in r+x)
    a,b,*_=terms.ring.gens()
    assert terms.bit(r[1]-r[0],1)==terms.bit(terms.reduce(a*a*(a+b)**2),0)
    row=expanded(terms.reduce(r[3]-r[2]),terms.mod)
    assert all(int(co)%8==0 for co in row.to_dict().values())
    corner=row.subs({3:0,4:0})
    decoded={m:int(co)//8%2 for m,co in corner.to_dict().items() if int(co)//8%2}
    assert decoded=={(j,0,0,0,0,0,0,0):1 for j in (2,3,4)}
    print("The reciprocal T chart uses no inverse of 1/T, so the entire ray beyond the 36 position is excluded.")


if __name__=="__main__":
    main()
