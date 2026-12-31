"""Integer cross-check for jets-X/XI. No claim of geometric verification."""
from itertools import product
from math import comb

def dimensions(p):
    n = 2*p
    N = n + 1
    h,b = (6,1) if p == 2 else ((4,1) if p <= 4 else (3,(p-3)//2))
    r = N % b
    nm = N//b
    dim = r*comb(nm+h,h) + (b-r)*comb(nm-1+h,h)
    assert (p-1)*h >= N+1+(b-1)*(h-1)
    assert N-2 >= p+1 and 2*N-b-2*p >= p+1
    assert b<=p and nm+(r>0)<=13
    for a in range(p+1):
        for jtot in [2*a,2*a+1]:
            for i in range(a,jtot+1):
                s=jtot-i
                assert s<=p+1 and s+i<=2*p+1
                if s==n-1:
                    assert p==2 and i<=2
                else:
                    b0=n-1-s
                    jmax=i-1
                    assert b0>=max(1,p-2) and jmax<=b0+1
                    assert b0+2>=p
    return h,b,dim

def partitions(total,limit,length):
    if not total:
        yield ()
    elif length:
        for i in range(min(total,limit),0,-1):
            for rem in partitions(total-i,i,length-1):
                yield (i,)+rem

def bounded_compositions(total,m):
    if not m:
        if total==0:
            yield ()
        return
    for a in range(max(0,total-sum(m[1:])),min(total,m[0])+1):
        for rem in bounded_compositions(total-a,m[1:]):
            yield (a,)+rem

def connected(m,h):
    # Independent connected-components search for the canonical component.
    verts=list(bounded_compositions(h,m))
    todo=[verts.pop()]
    while todo:
        u=todo.pop()
        keep=[]
        for v in verts:
            if all(x+y<=a for x,y,a in zip(u,v,m)):
                todo.append(v)
            else:
                keep.append(v)
        verts=keep
    return not verts

if __name__=="__main__":
    for p in range(2,131):
        h,b,dim=dimensions(p)
        if p in (2,3,4,5,6,7,21,100,130):
            print(f"p={p} h={h} blocks={b} vector_dim={dim}")
    assert dimensions(21)[2]==285
    for h,mx_slots in [(3,13),(4,9),(6,5)]:
        c=0
        for m in partitions(2*h+1,2*h+1,mx_slots):
            assert connected(m,h),(h,m)
            c+=1
        bad=next(m for m in partitions(2*h,2*h,mx_slots)
                 if not connected(m,h))
        print(f"h={h} checked {c} minimal one-block shapes; total 2h can fail: {bad}")
    print("OK: finite integer consistency only.")
