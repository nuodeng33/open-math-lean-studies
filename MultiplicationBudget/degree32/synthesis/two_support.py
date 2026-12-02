"""Exact small interval checks on the common guarded six-variable B inverse."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"guarded_B"))
import recover as g


S=1<<512


class I:
    """Closed interval in units 2^-512, with integer outward rounding."""
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        self.lo,self.hi=lo,hi
    def __bool__(self):
        return self.lo!=0 or self.hi!=0
    def __add__(self,b):
        if not isinstance(b,I): b=point(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if not isinstance(b,I): b=point(b)
        xs=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(xs)//S,-((-max(xs))//S))
    __rmul__=__mul__
    def inv(self):
        if self.lo<=0<=self.hi: raise ArithmeticError("guard meets zero")
        return I((S*S)//self.hi,-((-S*S)//self.lo))


def point(x):
    if isinstance(x,I): return x
    q=Q(x)*S
    return I(q.numerator//q.denominator,-((-q.numerator)//q.denominator))


class Tape:
    """Hash-consed arithmetic from the repository's monic eliminations."""
    def __init__(self):
        self.nodes=[]
        self.cache={}
    def node(self,op,a,b=None):
        key=op,a,b
        if key not in self.cache:
            self.cache[key]=len(self.nodes)
            self.nodes.append(key)
        return Expr(self,self.cache[key])
    def ref(self,x):
        return x.i if isinstance(x,Expr) else self.node("const",Q(x)).i


class Expr:
    __slots__=("t","i")
    def __init__(self,t,i):
        self.t,self.i=t,i
    def __add__(self,b):
        if b==0: return self
        return self.t.node("+",self.i,self.t.ref(b))
    __radd__=__add__
    def __neg__(self):
        return self.t.node("-",self.t.ref(0),self.i)
    def __sub__(self,b):
        if b is self: return 0
        if b==0:return self
        return self.t.node("-",self.i,self.t.ref(b))
    def __rsub__(self,b):
        return self.t.node("-",self.t.ref(b),self.i)
    def __mul__(self,b):
        if b==0:return 0
        if b==1:return self
        return self.t.node("*",self.i,self.t.ref(b))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,Expr): return self*Q(1,b)
        return self.t.node("/",self.i,b.i)
    def __rtruediv__(self,b):
        return self.t.node("/",self.t.ref(b),self.i)


def program():
    t=Tape()
    p=[t.node("p",i) for i in range(31)]+[0,1]
    a,b,c,e,r,s=[t.node("x",i) for i in range(6)]
    oc,d=g.upper(p,a,b,c,e,0,r,s)
    h=g.divide_pivots(d,g.bases(oc,d)[1])[0]
    c1=g.reduction(p,oc,d)[0][19]/h[6]
    oc,d=g.upper(p,a,b,c,e,c1,r,s)
    rem,piv=g.reduction(p,oc,d)
    h=g.divide_pivots(d,g.bases(oc,d)[1])[0]
    t6,t5,t3=h[6],h[5],h[3]
    head=piv[-1]; delta=g.prefix_guard(oc,d)
    lam=t3+(d[10]-2*a)*t5+(d[9]-2*b)*t6
    oc[0]=(rem[15]-2*b*rem[18]-2*a*rem[17])/lam
    d[2]=(rem[18]-t6*oc[0])/head
    d[1]=(rem[17]-t5*oc[0])/head
    d[0]=g.reduction(p,oc,d)[0][11]/(head*delta)
    rem,_=g.reduction(p,oc,d)
    outs=[t.ref(rem[i]) for i in (10,9,7,6,5,3)]
    return t,outs


def evaluate(program,p,x):
    tape,outs=program
    val=[]; jac=[]; zero=(0,)*6
    for op,l,r in tape.nodes:
        if op in ("x","p","const"):
            val.append(x[l] if op=="x" else p[l] if op=="p" else point(l))
            jac.append(tuple(int(i==l) for i in range(6)) if op=="x" else zero)
            continue
        a=val[l]; b=val[r]; ja=jac[l]; jb=jac[r]
        if op=="+":
            v=a+b; j=tuple(aa+bb for aa,bb in zip(ja,jb))
        elif op=="-":
            v=a-b; j=tuple(aa-bb for aa,bb in zip(ja,jb))
        elif op=="*":
            v=a*b; j=tuple((aa*b if aa else 0)+(bb*a if bb else 0) for aa,bb in zip(ja,jb))
        else:
            bi=b.inv(); v=a*bi
            j=tuple((aa-(bb*v if bb else 0))*bi for aa,bb in zip(ja,jb))
        val.append(v); jac.append(j)
    return [val[i] for i in outs],[[point(a) for a in jac[i]] for i in outs]


def inverse(a):
    rows=[[Q(v.lo+v.hi,2*S) for v in r]+[Q(i==j) for j in range(6)]
          for i,r in enumerate(a)]
    for i in range(6):
        k=next(j for j in range(i,6) if rows[j][i])
        rows[i],rows[k]=rows[k],rows[i]
        p=rows[i][i]; rows[i]=[b/p for b in rows[i]]
        for j in range(6):
            if i!=j:
                q=rows[j][i]; rows[j]=[b-q*c for b,c in zip(rows[j],rows[i])]
    return [[point(Q(round(v*S),S)) for v in r[6:]] for r in rows]


def target(label):
    if label in ("evenpos","evenneg"):
        return [Q(0)]*30+[Q(1 if label=="evenpos" else -1),Q(0),Q(1)]
    if label=="quad16":
        return [Q(comb(16,j//2),2**(16-j//2)) if j%2==0 else Q(0) for j in range(33)]
    m=int(label);a=-Q(3*m,64);b=a+Q(3,2)
    # (X+a)^(32-m) (X+b)^m is already centered.
    return [sum(comb(32-m,k)*a**(32-m-k)*comb(m,j-k)*b**(m-j+k)
                for k in range(max(0,j-m),min(j,32-m)+1)) for j in range(33)]


def bound(a):
    return max(abs(a.lo),abs(a.hi))


def check(tape,label,center,coeffs=None):
    p=list(map(point,target(label) if coeffs is None else coeffs))
    assert p[31].lo==p[31].hi==0 and p[32].lo==p[32].hi==S
    x=[I(a,a) for a in center]
    vals,j=evaluate(tape,p,x)
    b=inverse(j)
    rad=S>>168
    # The target cube is in the 31 centered monic coordinates.
    pp=[z+I(-(S>>370),S>>370) for z in p[:31]]+p[31:]
    residual,_=evaluate(tape,pp,x)
    _,diff=evaluate(tape,pp,[v+I(-rad,rad) for v in x])
    lip=max(sum(bound(point(i==j)-sum(b[i][k]*diff[k][j] for k in range(6)))
                for j in range(6)) for i in range(6))
    off=max(bound(sum(z*a for z,a in zip(row,residual))) for row in b)
    assert lip<S//2 and off<rad//2,(label,lip,off,rad)
    # If I-BJ has norm <1, BJ and each square factor are invertible.
    print(label,"lip < 1/2, off < radius/2; quantitative B inverse verified")


def main():
    centers=json.loads((ROOT/"two_support_centers.json").read_text(encoding="utf-8"))
    assert set(centers)=={str(i) for i in range(3,17)}|{"evenpos","evenneg","quad16"}
    tape=program()
    for label,center in centers.items():
        assert len(center)==6 and all(type(i) is int for i in center)
        check(tape,label,center)


if __name__=="__main__":
    main()
