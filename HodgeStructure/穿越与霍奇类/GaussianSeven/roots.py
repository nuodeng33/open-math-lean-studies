"""Root permutation indices on real and imaginary labels, without GAP."""
from itertools import combinations,product
from collections import Counter
from witness import blocks,reflection
from inputs import read

def pair(i,j,s=-1):
    return tuple(2*int(k==i)+2*s*int(k==j) for k in range(1,9))

def roots():
    first=[pair(i,j,s) for i,j in combinations(range(1,9),2) for s in (1,-1)]
    return set(first+[tuple(-t for t in x) for x in first]+
        [x for x in product((-1,1),repeat=8) if x.count(-1)%2==0])

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def ref(x,y):
    q=dot(x,y)
    assert q%4==0
    return tuple(a-(q//4)*b for a,b in zip(x,y))

def apply(a,x):
    return tuple(dot(row,x) for row in a)

def a2pairs():
    ab=[(pair(1,2),pair(2,3)),(pair(4,5),pair(5,6)),
        (pair(7,8),(-1,-1,-1,1,1,1,-1,1)),
        (pair(7,8,1),(1,1,1,1,1,1,-1,-1))]
    r=roots()
    for j,(x,y) in enumerate(ab):
        assert x in r and y in r and dot(x,y)==-4
        for s,t in ab[:j]:
            assert all(dot(i,k)==0 for i in (x,y) for k in (s,t))
    return ab

def class_act(num):
    J=((0,-1),(1,0));S=((0,1),(1,0));II=((1,0),(0,1))
    mats={5:blocks(J,J,J,J),170:blocks(J,J,S,II),26:reflection(1,2,-1),
          28:reflection(1,2,-1)}
    if num in mats:return lambda x:apply(mats[num],x)
    assert num in (9,66)
    aa=a2pairs()
    def act(x):
        y=x
        for j,(a,b) in enumerate(aa):
            if j<3 or num==9:y=ref(y,b)
            y=ref(y,a)
        return tuple(-u for u in y)
    return act

def orbits(num):
    mat=class_act(num)
    def act(pair):
        q,x=pair;y=mat(x)
        if num==26:return q,y
        return 1-q, (tuple(-t for t in y) if q else y)
    labels={(q,x) for q in [0,1] for x in roots()}
    assert len(labels)==480
    assert {act(x)for x in labels}==labels
    lens=Counter()
    while labels:
        x=next(iter(labels))
        k=0;y=x
        while True:
            labels.remove(y)
            y=act(y)
            k+=1
            if y==x:break
        lens[k]+=1
    print(num,sorted(lens.items()))
    return 480-sum(lens.values())

def main():
    if not __debug__:raise SystemExit("Run without -O")
    data=read()["E8"]
    for k in (9,28,66,170):
        assert data["spectra"].count(data["spectra"][k-1])==1
    ix={k:orbits(k) for k in (5,26,28,170,9,66)}
    assert ix=={5:240,26:114,28:360,170:348,9:440,66:438}
    for b,c,n,g in [(5,170,13,556),(5,28,11,448),(9,66,9,473),(9,9,10,531)]:
        assert ix[b]+ix[c]+ix[26]*n == 2*g-2+960
        print("Classes",b,c,"reflections",n,"genus",g)
if __name__=="__main__":main()
