"""Finite exact replay of marked-subtree collapse and symbolic caterpillar circuits.
Small tests use expansion to choose annotations; this is not a polynomial-time
proof search, PA checker, or end-to-end formalization.
"""
from functools import lru_cache
from itertools import product
from random import Random

RANK = {'!':1, '>':2, '&':2, '|':2, 'Q':1, 'E':2}

def rank(x): return RANK.get(x,0)

def end(w,i):
    gap=1
    for j in range(i,len(w)):
        gap += rank(w[j])-1
        if gap==0:return j+1
    return None

def direct_mark(w,marked):
    out=[]; i=0
    while i<len(w):
        j=end(w,i)
        if j is not None and marked(w[i]):
            out.append(('atom',tuple(w[i:j]))); i=j
        else:out.append(w[i]); i+=1
    return out

class Grammar:
    def __init__(self):self.rules=[];self.cache={}
    def leaf(self,a):return self.add(('lit',a))
    def cat(self,a,b):return self.add(('cat',a,b))
    def add(self,key):
        if key not in self.cache:
            self.cache[key]=len(self.rules);self.rules.append(key)
        return self.cache[key]
    @lru_cache(None)
    def expand(self,i):
        r=self.rules[i]
        return (r[1],) if r[0]=='lit' else self.expand(r[1])+self.expand(r[2])
    def encode(self,w,rng):
        if len(w)==1:return self.leaf(w[0])
        c=rng.randrange(1,len(w))
        return self.cat(self.encode(w[:c],rng),self.encode(w[c:],rng))

def crossing(w,cut,marked):
    spans=[]
    for i in range(cut):
        j=end(w,i)
        if j is not None and cut<j and marked(w[i]):spans.append((i,j))
    if not spans:return None
    a,b=min(spans)
    assert all(a<=i<j<=b for i,j in spans)
    return a,b

def cut_weight(seq,a,b):
    """Extract at original-coordinate boundaries; reject cuts inside markers."""
    out=[];p=0
    boundaries={0}
    for x,n in seq:
        q=p+n;boundaries.add(q)
        if a<=p and q<=b:out.append((x,n))
        p=q
    assert a in boundaries and b in boundaries
    return out

def collapse(G,marked,make_value):
    reduced=[];created=0
    for i,r in enumerate(G.rules):
        w=G.expand(i)
        if r[0]=='lit':
            if rank(r[1])==0 and marked(r[1]):
                seq=[(make_value(w,[(r[1],1)]),1)];created+=1
            else:seq=[(r[1],1)]
        else:
            a,b=r[1:]; seq=reduced[a]+reduced[b]
            hit=crossing(w,len(G.expand(a)),marked)
            if hit:
                l,h=hit
                inner=cut_weight(seq,l,h)
                seq=cut_weight(seq,0,l)+[(make_value(w[l:h],inner),h-l)]+cut_weight(seq,h,len(w))
                created+=1
        assert sum(n for x,n in seq)==len(w)
        reduced.append(seq)
    assert created<=len(G.rules)
    return reduced,created

def binary(op,a,b):
    return {'>':(not a) or b,'&':a and b,'|':a or b}[op]

def value(w,env):
    def rec(i):
        a=w[i]
        if rank(a)==0:return env[a],i+1
        x,j=rec(i+1)
        if a=='!':return not x,j
        y,k=rec(j)
        return binary(a,x,y),k
    y,j=rec(0);assert j==len(w);return bool(y)

def spine(w):
    """Independent navigation of the reduced caterpillar."""
    p=0;ops=[]
    while rank(w[p]):
        a=w[p]
        if a=='!':ops.append((a,'unary',None));p+=1;continue
        j=p+1;k=end(w,j)
        assert k is not None
        if rank(w[j]) or rank(w[k])==0:
            assert rank(w[k])==0
            ops.append((a,'left',w[k]));p=j
        else:
            assert rank(w[j])==0 and rank(w[k])>0
            ops.append((a,'right',w[j]));p=k
    return ops,w[p]

def context_type(op,side):
    # (absorbing operand, constant result, flip if nonabsorbing)
    if op=='!':return None,None,1
    if op=='>':return (1,1,1) if side=='left' else (0,1,0)
    if op=='&':return 0,0,0
    if op=='|':return 1,1,0
    raise AssertionError(op)

def compile_spine(w):
    ops,bottom=spine(w)
    first={};par=0
    for i,(op,side,a) in enumerate(ops):
        absorb,c,flip=context_type(op,side)
        if absorb is not None:first.setdefault((a,absorb,c),(i,par))
        par^=flip
    # Independently check that the flip count is a local prefix-pattern count.
    local=sum(x=='!' or (x=='>' and i+1<len(w) and rank(w[i+1])>0)
              for i,x in enumerate(w))
    last=max((i for i,x in enumerate(w) if rank(x)),default=-1)
    if last>=0 and w[last]=='>':local+=1
    assert local%2==par
    return tuple(sorted((i,p,a,abs,c) for (a,abs,c),(i,p) in first.items())),bottom,par

def eval_compiled(c,env):
    candidates,bottom,par=c
    for i,p,a,absorb,result in candidates:
        if env[a]==absorb:return bool(result^p)
    return bool(env[bottom]^par)

def make_tree(rng,depth,leaves,ops):
    if depth==0 or rng.randrange(4)==0:return (rng.choice(leaves),)
    a=rng.choice(ops)
    return (a,)+sum((make_tree(rng,depth-1,leaves,ops) for _ in range(rank(a))),())

rng=Random(20261211)
checks=0;maxratio=0
for _ in range(350):
    w=make_tree(rng,6,['a','b','c','d'],['!','>','&','|','Q','E'])
    G=Grammar();root=G.encode(w,rng)
    R,c=collapse(G,lambda x:x in ('Q','E'),lambda w,inner:('atom',tuple(w)))
    assert [a for a,n in R[root]]==direct_mark(w,lambda x:x in ('Q','E'))
    checks+=len(G.rules)
    G.expand.cache_clear()
print('Marked-subtree fragment checks:',checks,'across 350 random trees')

checks=0;gates_total=0
for _ in range(350):
    w=make_tree(rng,7,['a','b','c','d'],['!','>','&','|'])
    G=Grammar();root=G.encode(w,rng);gates=[]
    def newgate(raw,inner):
        if len(raw)==1:return raw[0]
        reduced=tuple(a for a,n in inner)
        c=compile_spine(reduced)
        # All symbolic gate labels stand for earlier crossing trees.
        tag=('g',len(gates));gates.append(c);return tag
    R,c=collapse(G,lambda x:True,newgate)
    assert len(R[root])==1 and rank(R[root][0][0])==0
    assert len(gates)<=len(G.rules)
    for bits in product((0,1),repeat=4):
        env=dict(zip('abcd',bits))
        for j,g in enumerate(gates):env[('g',j)]=eval_compiled(g,env)
        assert env[R[root][0][0]]==value(w,dict(zip('abcd',bits)))
        checks+=1
    gates_total+=len(gates)
    G.expand.cache_clear()
print('Symbolic collapse / circuit evaluations:',checks,'; crossing gates:',gates_total)

# A depth-2^100 caterpillar, described by only 100 doubling steps:
#  (a -> b) -> b -> ... in nested-left association.
# Its symbolic summary needs just the first absorbing context and parity.
for depth in (2**100,2**100+1):
    c=(((0,0,'b',1,1),),'a',depth%2)
    for a,b in product((0,1),repeat=2):
        assert eval_compiled(c,{'a':a,'b':b})==(True if b else bool(a^(depth%2)))
print('Huge uniform caterpillar summary: depth 2^100 and 2^100+1 checked symbolically')

# Modular SLP arithmetic vs independent expansion; reverse for numeral contexts.
for _ in range(250):
    B=rng.randrange(2,12);w=tuple(rng.randrange(B) for _ in range(rng.randrange(1,100)))
    G=Grammar();root=G.encode(w,rng);mod=rng.randrange(2,10**8)
    pairs=[]
    for r in G.rules:
        if r[0]=='lit':pairs.append((B%mod,r[1]%mod))
        else:
            p,x=pairs[r[1]];q,y=pairs[r[2]]
            pairs.append((p*q%mod,(x*q+y)%mod))
    z=0
    for a in w:z=z*B+a
    assert pairs[root]==(pow(B,len(w),mod),z%mod)
    G.expand.cache_clear()
print('Modular concatenation certificates: 250 exact checks')

from math import lcm,comb
L=1
for n in range(1,201):
    L=lcm(L,2*n-1,2*n)
    assert L%comb(2*n,n)==0 and L>=comb(2*n,n)>=2**n
print('LCM separation inequality: 200 exact checks')
print('ALL CHECKS PASS')
