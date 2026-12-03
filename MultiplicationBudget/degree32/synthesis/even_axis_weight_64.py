"""Exact Laurent Hensel charts at the weight-64 mixed position."""
from flint import nmod_mpoly_ctx
from math import comb
from even_axis_binary_32 import normalized_rows

WEIGHT=(-6,-5,-3,-3,-10,2,-3,-6,-2,-6)


class Laurent:
    def __init__(self,names,modulus):
        self.n=len(names)
        self.ring=nmod_mpoly_ctx.get(tuple(names)+tuple('i'+s for s in names),modulus)
        self.mod=modulus
    def red(self,p):
        data={}
        for m,co in p.to_dict().items():
            e=[int(m[j]-m[j+self.n]) for j in range(self.n)]
            k=tuple(max(0,i) for i in e)+tuple(max(0,-i) for i in e)
            data[k]=(data.get(k,0)+int(co))%self.mod
        return self.ring.from_dict(data)
    def mon(self,e):
        return tuple(max(0,j) for j in e)+tuple(max(0,-j) for j in e)
    def eval(self,p,x):
        cache={}
        res=self.ring.constant(0)
        for m,co in p.to_dict().items():
            z=self.ring.constant(int(co)%self.mod)
            for j,n in enumerate(m):
                if n and z:
                    if (j,n) not in cache:cache[j,n]=self.red(x[j]**n)
                    z=self.red(z*cache[j,n])
            res+=z
        return self.red(res)
    def bit(self,p,level):
        assert all(int(c)%2**level==0 for c in p.to_dict().values())
        return self.ring.from_dict({m:int(c)//2**level%2 for m,c in p.to_dict().items()})


def horizontal(depth):
    Z,fs=normalized_rows(WEIGHT)
    L=Laurent(('a','b','c','t','q'),2**(depth+1))
    a,b,c,t,q,ia,ib,ic,it,iq=L.ring.gens();zero=L.ring.constant(0)
    x=[zero,c,b+a+1,a,a*a*t,q-1,zero,zero,zero,zero]
    piv=[(0,0,ia**4),(7,6,ib),(5,7,ia**4),(1,9,ib),(2,8,ia**2*it)]
    # Check triangularity on the full remaining polynomial ring before
    # substituting the numerically or formally determined digits.
    F=nmod_mpoly_ctx.get(Z.names(),2)
    original=[F.from_dict({m:int(v)%2 for m,v in row.to_dict().items()}) for row in fs]
    V,C,B,A,T,E,L0,H,S,K=F.gens()
    shift=list(F.gens());shift[2]=B+A+1;shift[4]=A*A*T
    fr=[p.compose(*shift) for p in original]
    assert fr[7]==B*(L0+(A+1)*(E+1))+A*A
    expected=(A**4,B,A**4,B,A*A*T)
    for k0,(row,col,_) in enumerate(piv):
        assert fr[row].degrees()[col]==1 and fr[row].derivative(col)==expected[k0]
        assert all(fr[row].degrees()[j]<=0 for _,j,_ in piv[k0+1:])
    for j in range(depth):
        for idx,col,inv in piv:
            val=L.bit(L.eval(fs[idx],x),j)
            x[col]+=2**j*L.bit(L.red(val*inv),0)
        assert all(not L.bit(L.eval(fs[idx],x),j) for idx,_,_ in piv)
    for i,z in ((0,c+a+b*(t+a)),(6,q*(a+1)+a*a*ib),
                (7,q*(c+a)+(t+a)*a*a*ib),(9,a*a),(8,a+1+(t+a)**2*it)):
        assert L.bit(x[i],0)==L.bit(L.red(z),0)
    out=[L.eval(fs[j],x) for j in (3,4,6,8,9)]
    assert L.bit(out[0],0)==L.bit(L.red(a**4*(t+a)**2*ib),0)
    return L,x,out


def expand_t(L,f):
    # Substitute T=a+X, B=a*x and X²=2z, including negative powers.
    W=Laurent(('a','x','c','q','z','X'),L.mod)
    data={}
    for mon,co in f.to_dict().items():
        aa,bb,cc,tt,qq=[int(mon[j]-mon[j+5]) for j in range(5)]
        assert cc>=0 and qq>=0
        for k in range(2*(L.mod.bit_length()-1)):
            if tt>=0 and k>tt:break
            coeff=comb(tt,k) if tt>=0 else (-1)**k*comb(k-tt-1,k)
            e=W.mon((aa+bb+tt-k,bb,cc,qq,k//2,k%2))
            data[e]=(data.get(e,0)+int(co)*coeff*2**(k//2))%W.mod
    return W,W.ring.from_dict(data)


def main():
    L,_,r=horizontal(4)
    W,f3=expand_t(L,r[0])
    _,last=expand_t(L,r[4]-r[3])
    a,x,c,q,z,X,ia,ix,*_=W.ring.gens()
    origin={4:0,5:0}
    # Divide in the entire quadratic chart, not after setting z=X=0;
    # the subsequent substitution records a reduction at a true odd-e point.
    assert W.bit(last,3).subs(origin)==W.bit(W.red(a**3*ix*(x*x+1)),0)
    assert W.bit(f3,1).subs(origin)==W.bit(W.red(a**3*ix*(c+a*(x**3*q+x*q+1))),0)
    print("Weight 64: (R9-R8)/8 forces x=1, R3/2 then gives c=a.")
    print("The true Laurent reconstruction of the octic odd constant makes the torus variable g zero.")


if __name__=="__main__":
    main()
