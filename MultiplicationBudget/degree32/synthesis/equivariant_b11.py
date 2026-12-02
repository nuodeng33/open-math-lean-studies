"""Formal elimination at a C11-fixed B preimage. Standard-library exact arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'alternative'))
from normalize import CHARTS, weights


def rref(rows):
    a=[list(map(Q,r)) for r in rows]
    i=0
    piv=[]
    for j in range(len(a[0])):
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]
        v=a[i][j];a[i]=[u/v for u in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                v=a[k][j];a[k]=[x-v*y for x,y in zip(a[k],a[i])]
        piv.append(j);i+=1
    return a,piv


@lru_cache(None)
def plus(i,j):
    return tuple(x+y for x,y in zip(i,j))


def wt(i):
    return i[0]+2*i[1]+2*i[2]


ZERO=(0,0,0)
class Ring:
    def __init__(self,cut):
        self.cut=cut
    def add(self,a,b):
        if not a:return b
        if not b:return a
        c=a.copy()
        for k,v in b.items():
            c[k]=c.get(k,0)+v
            if not c[k]: del c[k]
        return c
    def mul(self,a,b):
        if not a or not b:return {}
        c={}
        for k,v in a.items():
            for l,w in b.items():
                h=plus(k,l)
                if wt(h)<=self.cut:c[h]=c.get(h,0)+v*w
        return {k:v for k,v in c.items() if v}
    def value(self,raw):
        def term(d,s):
            return [{}]*d+[s] if s else []
        def add(a,b):
            if len(a)<len(b):a,b=b,a
            return [self.add(x,y) for x,y in zip(a,b)]+a[len(b):]
        def scale(a,b):
            return [self.mul(x,b) for x in a]
        def product(a,b):
            out=[{} for _ in range(len(a)+len(b)-1)]
            for i,x in enumerate(a):
                if x:
                    for j,y in enumerate(b):
                        if y:out[i+j]=self.add(out[i+j],self.mul(x,y))
            return out
        one={ZERO:1}
        bank=[term(i,one) for i in range(3)]
        g=add(term(4,one),term(3,raw[0]));bank.append(g)
        c=add(product(g,g),add(term(6,raw[1]),add(term(5,self.add(raw[2],self.mul(raw[0],raw[1]))),term(3,raw[3]))))
        bank.append(c);i=4
        for pair in CHARTS['20x12'][1]:
            fac=[]
            for h in pair:
                f=bank[h]
                for j in range(1,h):f=add(f,scale(bank[j],raw[i]));i+=1
                fac.append(f)
            bank.append(product(*fac))
        y=bank[-1]
        for k,f in enumerate(bank[:-1]):y=add(y,scale(f,raw[25+k]))
        return y[:32]


def normal_form(u,v,cut):
    ring=Ring(1)
    raw=[{} for _ in range(32)];raw[9]={ZERO:u};raw[21]={ZERO:v}
    base=ring.value(raw)
    unit=(1,0,0)
    cols=[]
    for i in range(32):
        t=raw[:];t[i]=ring.add(t[i],{unit:1})
        cols.append([y.get(unit,0) for y in ring.value(t)])
    deg=CHARTS['20x12'][0];sw=weights('20x12')[0]+[32-d for d in deg[:-1]]
    blocks=[];free=[];coker=[]
    for w in range(11):
        ii=[i for i in range(32) if 3*sw[i]%11==w]
        jj=[i for i in range(32) if 3*(32-i)%11==w]
        mat=[[cols[i][j] for i in ii] for j in jj]
        _,cp=rref(mat);_,rp=rref(list(map(list,zip(*mat))))
        piv=[ii[i] for i in cp];rows=[jj[j] for j in rp]
        r=len(piv)
        iv,_=rref([[cols[i][j] for i in piv]+[int(h==k) for h in range(r)] for k,j in enumerate(rows)])
        blocks.append((piv,rows,[line[r:] for line in iv]))
        free.extend((w,i) for i in ii if i not in piv)
        coker.extend((w,j) for j in jj if j not in rows)
    assert [w for w,_ in free]==[1,2,2] and [w for w,_ in coker]==[4,5,9],(u,v,free,coker)
    for k,(_,i) in enumerate(free):
        e=tuple(int(j==k) for j in range(3));raw[i]={e:1}
    for n in range(1,cut+1):
        ring.cut=n
        y=ring.value(raw)
        piv,rows,iv=blocks[n%11]
        for j in range(n//2+1):
            for k in range((n-2*j)//2+1):
                e=(n-2*j-2*k,j,k);rhs=[y[row].get(e,0) for row in rows]
                for row,i in zip(iv,piv):
                    x=-sum(a*b for a,b in zip(row,rhs))
                    if x:raw[i][e]=x
    y=ring.value(raw)
    for _,rows,_ in blocks:
        assert all(y[r]==base[r] for r in rows)
    return [{e:k for e,k in y[j].items() if e!=ZERO} for _,j in coker],free,coker


if __name__=='__main__':
    for u,v,leading in [(2,3,Q(1,18)),(3,2,Q(3,56))]:
        eq,f,c=normal_form(Q(u),Q(v),4)
        assert f==[(1,24),(2,20),(2,27)] and c==[(4,27),(5,23),(9,29)]
        assert eq[0]=={(0,0,2):leading}
        print("symmetric B branch",u,v,"rank 29; reduced degree-27 quadratic =",leading,"z²")
