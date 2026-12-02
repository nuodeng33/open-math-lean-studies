"""Check native leading equations and their Jacobians for 240 geometric points.

The JSON lists A-polynomials and the eight other coordinates modulo each
polynomial, all in ascending powers. Irreducibility is not assumed.
"""
from pathlib import Path
import json


P = 1009


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def plus(a,b,sign=1,prime=P):
    r=a[:]+[0]*max(0,len(b)-len(a))
    for i,x in enumerate(b):
        r[i]=(r[i]+sign*x)%prime
    return trim(r)


def times(a,b,prime=P):
    if not a or not b:
        return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return trim([x%prime for x in r])


def divrem(a,b,prime=P):
    a=a[:]
    q=[0]*max(0,len(a)-len(b)+1)
    inv=pow(b[-1],-1,prime)
    while a and len(a)>=len(b):
        k=len(a)-len(b)
        m=a[-1]*inv%prime
        q[k]=m
        for j,x in enumerate(b):
            a[k+j]=(a[k+j]-m*x)%prime
        trim(a)
    return trim(q),a


def gcd(a,b):
    while b:
        a,b=b,divrem(a,b)[1]
    return a


class Residue:
    modulus=[]

    def __init__(self,a):
        if isinstance(a,Residue):
            self.v=a.v
        elif isinstance(a,int):
            self.v=trim([a%P])
        else:
            self.v=divrem(a,self.modulus)[1]

    def __add__(self,b):
        return Residue(plus(self.v,Residue(b).v))
    __radd__=__add__

    def __neg__(self):
        return Residue([(-x)%P for x in self.v])

    def __sub__(self,b):
        return self+(-Residue(b))

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        return Residue(times(self.v,Residue(b).v))
    __rmul__=__mul__

    def unit(self):
        return len(gcd(self.modulus,self.v))==1

    def inverse(self):
        a,b=self.modulus,self.v
        u,v=[],[1]
        while b:
            q,r=divrem(a,b)
            a,b=b,r
            u,v=v,plus(u,times(q,v),-1)
        assert len(a)==1
        return Residue(times(u,[pow(a[0],-1,P)]))


class Jet:
    def __init__(self,x,dx=0):
        if isinstance(x,Jet):
            self.x,self.dx=x.x,x.dx
        else:
            self.x,self.dx=Residue(x),Residue(dx)

    def __add__(self,b):
        b=Jet(b)
        return Jet(self.x+b.x,self.dx+b.dx)
    __radd__=__add__

    def __neg__(self):
        return Jet(-self.x,-self.dx)

    def __sub__(self,b):
        return self+(-Jet(b))

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        b=Jet(b)
        return Jet(self.x*b.x,self.x*b.dx+self.dx*b.x)
    __rmul__=__mul__

    def __truediv__(self,n):
        assert isinstance(n,int)
        return self*pow(n,-1,P)

    def __pow__(self,n):
        assert n>=1
        v=self
        for _ in range(1,n):
            v=v*self
        return v


def native(Y,x):
    A,s,c2,c1,t,a,lam,z,w=x
    l=Jet(Y[29])/2
    k=(Y[30]-3*A)/2
    chi=(Y[27]-(Y[30]+3*A)*l)/3
    h=chi-A*l+2*k*l
    c=[1,0,A,0,s,chi,c2,c1,t]
    f=[Jet(1)]
    W=[Jet(1)]
    tau=[Jet(1)]
    for j in range(1,18):
        f.append(Jet(Y[32-j])-sum(c[i]*f[j-i] for i in range(2,min(j,8)+1)))
        W.append((f[j]-sum(W[i]*W[j-i] for i in range(1,j)))/2)
        if j<=9:
            tau.append(W[j]-sum(c[i]*tau[j-i] for i in range(2,min(j,8)+1)))
    T=(tau[6],tau[7],tau[9]+A*tau[7])
    K=(2*k-A,2*l,2*k*l-chi)
    I=(s-A*A,chi,c1-A*chi)
    rows=[W[13],W[14]+w,W[15],W[17]-l*w,2*lam*z-l-a*a*T[1],-2*h*lam*w-2*z]
    rows += [2*lam*(v-a*tt)-a**3*b-3*a*a*jj for v,tt,b,jj in zip(I,T,K,(1,0,l))]
    return rows,[a,h,lam,z,w,T[1],3*a*h/2+2*l]


def nonsingular(m):
    for col in range(9):
        k=next((i for i in range(col,9) if m[i][col].unit()),None)
        assert k is not None
        m[col],m[k]=m[k],m[col]
        rec=m[col][col].inverse()
        for j in range(col+1,9):
            factor=m[j][col]*rec
            m[j]=[x-factor*y for x,y in zip(m[j],m[col])]


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    doc=json.loads(Path(__file__).with_name("five-third-rur.json").read_text())
    assert doc["prime"]==P and doc["head"][-2:]==[0,1]
    product=[1]
    degrees=[]
    for entry in doc["entries"]:
        m=entry["modulus"]
        assert m[-1]==1 and len(m)>=2 and len(entry["coordinates"])==8
        assert len(gcd(m,[(j*m[j])%P for j in range(1,len(m))]))==1
        assert len(gcd(product,m))==1
        product=times(product,m)
        Residue.modulus=m
        values=[[0,1]]+entry["coordinates"]
        cols=[]
        for j in range(9):
            rows,guards=native(doc["head"],[Jet(v,int(i==j)) for i,v in enumerate(values)])
            assert all(not row.x.v for row in rows)
            assert all(g.x.unit() for g in guards)
            cols.append([r.dx for r in rows])
        nonsingular(cols)
        degrees.append(len(m)-1)
    assert len(product)-1==sum(degrees)==240
    print("F1009: all nine leading rows, seven units, squarefree disjoint A coordinates")
    print("Certified simple geometric points:",sum(degrees),"modulus degrees:",degrees)


if __name__=="__main__":
    main()
