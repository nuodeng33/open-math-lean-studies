"""Expand individual slots, allowing the n=1 marked slot to have coefficient 2."""
from collections import Counter
from itertools import combinations
from collections import defaultdict
class Ring:
    def __init__(self,p,n):
        self.p=p; self.n=n
        self.val={}; self.terms=[]
        for j in range(n):self.val['v',j]=1+(j==0)
        for j in range(n):
            self.val.update({('u',j,t):t for t in range(2,p)})
            self.terms.append([('v',j),('v',(j+1)%n)]+[('u',j,t) for t in range(2,p)])
        self.keys=[('v',0),('u',0,2)]+([('u',n-1,2)] if n>1 else [])
    def arm(self,X,k):
        # k repeated-2 edges, followed by one terminal.
        self.x=[X]+[('a',j) for j in range(k+1)]
        for j in range(k+1):
            self.val[self.x[j+1]]=1 if j==k else 2
            self.val.update({('b',j,u):u for u in range(1,self.p) if u!=2})
            self.terms.append([self.x[j],self.x[j+1]]+
                        [('b',j,u) for u in range(1,self.p) if u!=2])
    def columns(self):
        a=defaultdict(list)
        for j,t in enumerate(self.terms):
            for i in t:a[i].append(j)
        return a
    def legal(self):
        a=self.columns(); p=self.p
        options=[set(range(p)) for t in self.terms]
        ends=[[] for t in self.terms]
        for i,J in a.items():
            if min(J)==max(J):options[J[0]].discard(self.val[i]*pow(len(J),-1,p)%p)
            else:ends[max(J)].append((self.val[i],J))
        def rec(u):
            if len(u)==len(self.terms):
                yield u;return
            for z in options[len(u)]:
                w=u+[z]
                if all((v-sum(w[i] for i in J))%p for v,J in ends[len(u)]):
                    yield from rec(w)
        return list(rec([]))
    def odd(self,v):
        c=Counter(v)
        return tuple(c[j]-c[self.p-j] for j in range(1,(self.p+1)//2))
    def shifted(self,x,extra):
        y=dict(self.val)
        for j,t in enumerate(self.terms):
            for i in t:y[i]=(y[i]-x[j])%self.p
        for i,r in extra.items():y[i]=(y[i]-r)%self.p
        assert all(y.values())
        return y
    def change(self,y):
        return tuple(a-b for a,b in zip(self.odd(y.values()),self.odd(self.val.values())))
    def activation(self,K):
        x=[1]*self.n
        for i in K:
            if i[0]=='u':x[i[1]]=2
        return x
    def opposite(self):
        x=self.activation([self.x[0]])+[2]*(len(self.x)-1)
        assert self.legal()==[[0]*len(x),x]
        y=self.shifted(x,{})
        assert self.odd(y.values())==self.odd(self.val.values())==(0,)*((self.p-1)//2)
        assert all(1<=(v-y[i])%self.p<=4 for i,v in self.val.items())
        assert all(y[i]==self.p-2 for i in self.x[:-1])
        assert y[self.x[-1]]==y['b',len(self.x)-2,1]==self.p-1
        z=0 if self.x[0][0]=='v' else (1 if self.x[0][1]==0 else self.n-1)%self.n
        for j in range(self.n):
            assert y['v',j]==self.p-1-(j==z)
            assert sorted(y['u',j,t] for t in range(2,self.p))==list(range(1,self.p-1))
        for j,t in enumerate(self.terms):
            v=1+(j in (z,(z-1)%self.n) if j<self.n else j<len(self.terms)-1)
            if self.n==1 and j==0:
                assert y['v',0]==self.p-2
                continue
            assert sorted(y[i] for i in t)==sorted([*range(1,self.p),self.p-v]),(self.n,self.x[0],z,j,v,t)

def exercise():
    c=Counter()
    for p in (11,13,17,19,23,29,31):
        for n in range(1,14):
            r=Ring(p,n)
            assert r.legal()==[[0]*n]
            for X in r.keys:
                for q in ([2] if n==1 else range(1,p)):
                    y=r.shifted(r.activation([X]),{X:q})
                    assert r.change(y)==r.odd([1,1,p-2,p-q])
                    c['single']+=1
                for k in range(11):
                    a=Ring(p,n)
                    a.arm(X,k);a.opposite()
                    c['theta']+=1
            if n==1:continue
            for X,Y in combinations(r.keys,2):
                y=r.shifted(r.activation([X,Y]),{X:2,Y:2})
                # The path itself contributes two copies of [2] after deleting its endpoints.
                d=tuple(u+v for u,v in zip(r.change(y),r.odd([2,2])))
                expr=[1,1,1,p-3] if X[0]=='v' or n==2 else [1]*4+[p-2]*2
                assert d==r.odd(expr),(p,n,X,Y,d)
                c['double']+=1
    print(dict(c))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use with assertions enabled')
    exercise()
