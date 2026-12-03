"""Second-order slope tests for the last rational high corner.

This computes two native resultants in a truncated series ring with a free
slope w. The rank-one and rank-two constant algebras cover the three residue
directions; no interpolation or choice among numerical roots enters the proof.
"""
from collections import defaultdict
from math import comb
from flint import fmpq,fmpq_mat,fmpq_poly,fmpq_mpoly_ctx
from balanced_sigma_corner import infinity_chart,raw_low


class ShapeSeries:
    """Truncated coefficients in Q[t,w] or Q[r,t,w]/(716r^2+405)."""
    def __init__(self,isotropic):
        self.ring=fmpq_mpoly_ctx.get(("r","t","w"))
        self.r,self.t,self.w=self.ring.gens()
        self.z,self.o=self.ring.constant(0),self.ring.constant(1)
        self.rel=self.r**2+self.o*fmpq(405,716) if isotropic else self.r
        self.n=(self.r*self.t if isotropic else self.z)+self.t**2*self.w
        self.u=self.o*fmpq(5,8)+self.n
        self.S=self.T=self.z


    def cut(self,f,m):return ((f%(self.t**m))%self.rel)
    def mul(self,f,g,m):return self.cut(f*g,m)
    def order(self,f):return min((k[1] for k in f.to_dict()),default=10**6)
    def powers(self,z,m,length):
        table=[self.o]
        for i in range(length):table.append(self.mul(table[-1],z,m))
        return table

    def group(self,f,high):
        raw=defaultdict(dict)
        for k,c in f.to_dict().items():
            if high:
                iq,is_,iu,it,a,x=k
            else:
                iq,iv,it,is_,iu,a,x=k
                assert not iv
            raw[a,x,it,is_,iq][iu]=c
        keep={}
        for key,co in raw.items():
            p=fmpq_poly([co.get(j,0) for j in range(max(co)+1)])
            keep[key]=p(fmpq_poly([fmpq(5,8),1]))
        return keep

    def evaluate(self,group,m):
        S,T=self.S,self.T
        nu=self.powers(self.n,m,max((v.degree() for v in group.values()),default=0))
        buckets=defaultdict(lambda:self.z)
        for (a,x,it,is_,iq),poly in group.items():
            if iq+is_+2*it>=m:continue
            val=sum((nu[j]*c for j,c in enumerate(poly.coeffs()) if j+iq+is_+2*it<m),self.z)
            buckets[a,x,it,is_]+=val*self.t**iq
        parts=defaultdict(lambda:self.z)
        for a,x in sorted({k[:2] for k in buckets}):
            acc=self.z
            for it in reversed(range(max(k[2] for k in buckets if k[:2]==(a,x))+1)):
                part=self.z
                for is_ in reversed(range(max((k[3] for k in buckets if k[:3]==(a,x,it)),default=0)+1)):
                    part=self.mul(part,S,m)+buckets[a,x,it,is_]
                acc=self.mul(acc,T,m)+part
            parts[a,x]=self.cut(acc,m)
        return parts

    def high(self,eq,phi,n):
        args=(eq,phi)
        base={0:0,1:0,2:fmpq(5,8),3:0}
        def cval(g):return g.subs(base).to_dict().get((0,0,0,0,0,0),fmpq(0))
        gs=[self.group(g,True) for g in args]
        js=[[self.group(g.derivative(i),True) for i in (1,3)] for g in args]
        j0=fmpq_mat([[cval(g.derivative(i)) for i in (1,3)] for g in args]).det()
        k=1
        while k<n:
            m=min(k*2,n)
            va,vb=(self.evaluate(g,m)[0,0] for g in gs)
            jac=[[self.evaluate(g,m)[0,0] for g in row] for row in js]
            (a,b),(c,d)=jac
            det=self.mul(a,d,m)-self.mul(b,c,m)
            inv=self.o/j0
            for _ in range(m.bit_length()):inv=self.mul(inv,2-self.mul(det,inv,m),m)
            self.S-=self.mul(inv,self.mul(d,va,m)-self.mul(b,vb,m),m)
            self.T-=self.mul(inv,self.mul(a,vb,m)-self.mul(c,va,m),m)
            k=m
        assert not any(self.evaluate(g,n)[0,0] for g in gs)
        assert self.order(self.T)>=2

def high_initial(initial,iso):
    e,h,f=[infinity_chart(g,True) for g in initial]
    B=ShapeSeries(iso);ord=60 if iso else 44
    B.high(e,h,ord+1)
    ff=B.evaluate(B.group(f,True),ord+1)[0,0]
    assert B.order(ff)==ord
    p=B.ring.from_dict({(k[0],0,k[2]):c for k,c in ff.to_dict().items() if k[1]==ord})
    return B,p


def native_initials(B,iso):
    from itertools import combinations
    # After removing proved powers of the uniformizer, 40 input slots suffice.
    n=40
    rs,l=raw_low()
    native=[infinity_chart(g,False) for g in rs]
    l=infinity_chart(l,False)
    assert all(k[5]<=1 and k[6]<=2-k[5] for k in l.to_dict())
    assert [max(sum(k[5:]) for k in g.to_dict()) for g in native]==[3]*6
    rows=[B.evaluate(B.group(g,False),n) for g in (native[0],native[2],native[3],l)]
    low,mid,high,L=rows
    assert all(not val for (i,j),val in L.items() if i>1)
    def proj(i):
        return [L.get((i,j),B.z) for j in range(max(j for ii,j in L if i==ii)+1)]
    den,num=proj(1),[-g for g in proj(0)]
    while not den[-1]:den.pop()
    while not num[-1]:num.pop()
    l_order=min(B.order(g) for g in den+num)
    den=[g//(B.t**l_order) for g in den];num=[g//(B.t**l_order) for g in num]
    prec=n-l_order
    def pm(f,g):
        r=[B.z]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                if x and y:r[i+j]+=B.mul(x,y,prec)
        return r
    def pw(g,n):
        r=[B.o]
        for _ in range(n):r=pm(r,g)
        return r
    def plug(row):
        deg=max(i for i,j in row)
        z=[B.z]*15
        for (i,j),v in row.items():
            if not v:continue
            prod=pm(pw(den,deg-i),pw(num,i))
            for k,c in enumerate(prod):z[j+k]+=B.mul(c,v,prec)
        while not z[-1]:z.pop()
        h=min(map(B.order,z))
        assert prec-h>15
        z=[g//B.t**h for g in z]
        if iso:
            # Replace X by t^2 Y, keeping the scalar change of the Sylvester determinant.
            z=[c*B.t**(2*j) for j,c in enumerate(z)]
            twist=min(map(B.order,z))
            return [c//B.t**twist for c in z],h+l_order*deg+twist,prec-h-twist
        return z,h+l_order*deg,prec-h
    raw=[plug(row) for row in rows[:3]]
    assert [len(z)-1 for z,w,m in raw]==[5,5,6]
    out=[]
    for j,extra in [(1,18),(2,19)]:
        f,fw,fmax=raw[0];g,gw,gmax=raw[j];nf,ng=len(f)-1,len(g)-1
        prec2=min(fmax,gmax,extra)
        M=[[B.z]*(nf+ng) for _ in range(nf+ng)]
        for i in range(ng):M[i][i:i+nf+1]=[B.cut(z,prec2) for z in f]
        for i in range(nf):M[ng+i][i:i+ng+1]=[B.cut(z,prec2) for z in g]
        partial={0:B.o}
        for i,row in enumerate(M):
            nxt={}
            for cols in combinations(range(len(M)),i+1):
                mask=sum(1<<j for j in cols)
                y=B.z
                for h,k in enumerate(cols):
                    v=partial[mask^(1<<k)]
                    if row[k] and v:
                        y+=(-1)**(i+h)*B.mul(row[k],v,prec2)
                nxt[mask]=y
            partial=nxt
        d=partial[(1<<len(M))-1]
        k=B.order(d)
        assert k<prec2,(k,prec2)
        init=B.ring.from_dict({(a,0,c):v for (a,power,c),v in d.to_dict().items() if power==k})
        absolute=fw*ng+gw*nf+k-(2*ng*nf if iso else 0)
        assert absolute==((77,98) if iso else (74,93))[j-1]
        out.append(init)
    return out


def reduction(f,head):
    from flint import nmod_poly
    p=8101
    coeff=[0]*(f.degrees()[2]+1)
    for (r,t,w),v in f.to_dict().items():
        assert t==0
        coeff[w]=(coeff[w]+int(v.numerator)*pow(int(v.denominator),-1,p)*pow(head,r,p))%p
    return nmod_poly(coeff,p)


def secondary(high):
    from pathlib import Path
    import re
    kernel=Path(__file__).with_name("BalancedSigmaAngular.lean").read_text(encoding="utf8")
    out=[]
    for iso in (False,True):
        B,first=high_initial(high,iso)
        native=native_initials(B,iso)
        for root in ((2965,5136) if iso else (0,)):
            f,g,h=(reduction(z,root) for z in (first,*native))
            common=f.gcd(g)
            print("Residue tangent",root,"degrees",f.degree(),g.degree(),h.degree(),
                  "gcd",common.degree(),common.gcd(h).degree(),flush=True)
            assert (f.degree(),g.degree(),h.degree())==((19,14,14) if iso else (3,11,9))
            assert common.degree()==(14 if iso else 2) and common.gcd(h).degree()==0
            section=kernel.split("def at"+str(root)+" : Certificate where",1)[1].split("set_option",1)[0]
            for label,poly in zip(("f","g","h"),(f,g,h)):
                row=re.search(r"^  "+label+r" := \[(.*?)\]$",section,re.MULTILINE).group(1)
                assert [int(v) for v in row.split(",")] == list(map(int,poly.coeffs()))
            out.append((root,f,g,h))
    return out


if __name__=="__main__":
    from balanced_sigma_general_projection import projections
    from balanced_sigma_rational_head import tangent
    _,e,h,f=projections(None,element=True)
    tangent((e,h,f))
    secondary((e,h,f))
