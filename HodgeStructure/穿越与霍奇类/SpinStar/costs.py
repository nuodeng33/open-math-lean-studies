"""Conjugate weights versus one globally fixed choice of duals."""
from itertools import product

def check(a,rows):
    n=len(rows)
    mx=max(a*s+sum(y*e+w*max(s,b*e) for (w,y,b),e in zip(rows,es))
           for s in (-1,1) for es in product((-1,1),repeat=n))
    closed=max(a+sum(w+abs(y) for w,y,b in rows),
               -a+sum(abs(y+b*w) for w,y,b in rows))
    def cost(js):
        return abs(a+sum(js))+sum(w+abs(y+b*j) for (w,y,b),j in zip(rows,js))
    js=[min(w,max(0,-b*y)) for w,y,b in rows]
    mn=min(cost(us) for us in product(*(range(w+1) for w,y,b in rows)))
    assert mx==closed==mn==cost(js)

def dependent():
    weights=set()
    for s,x,y in product((-1,1),repeat=3):
        for p,q in product((s,x),(s,y)):
            weights.add(p+q-s-x-y-s*x*y)
    assert weights=={-2,0,2}
    costs=[2+abs(-1+j+k)+abs(-1+j)+abs(-1+k)+1 for j,k in product((0,1),repeat=2)]
    assert min(costs)==4
    print("dependent companion weights",sorted(weights),"dual costs",costs)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O")
    for n,lim,cap in [(1,6,7),(2,3,3),(3,2,1)]:
        count=0
        for rows in product(product(range(cap+1),range(-lim,lim+1),(-1,1)),repeat=n):
            for a in range(-lim,lim+1):
                check(a,rows)
                count+=1
        print(n,"independent endpoints",count,"cases agree")
    dependent()
