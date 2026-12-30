"""Independent branch witness, spectra and invariant-space controls."""
from inputs import read, TABLES, CLASSES, SPECTRA
from functools import lru_cache
from itertools import chain

def matrix(f):
    return [[f(i,j) for j in range(8)] for i in range(8)]

def mul(a,b):
    t=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in t] for row in a]

def scale(a,c):
    return [[c*x for x in row] for row in a]

def tr(a):
    return sum(a[i][i] for i in range(8))

def blocks(*parts):
    return matrix(lambda i,j: parts[i//2][i%2][j%2] if i//2==j//2 else 0)

def reflection(i,j,sign):
    x=[int(k==i)+sign*int(k==j) for k in range(1,9)]
    return matrix(lambda a,b:int(a==b)-x[a]*x[b])

def signed_even(a):
    return (sum(x<0 for x in chain.from_iterable(a))%2==0 and
            mul(a,list(zip(*a)))==ident)

def reciprocal(p,f):
    assert f[-1]==1
    p=p.copy()
    q=[0]*(len(p)+1-len(f))
    for i in reversed(range(len(q))):
        q[i]=p[i+len(f)-1]
        for j,v in enumerate(f):
            p[i+j]-=q[i]*v
    assert not any(p)
    return q

@lru_cache(None)
def cyclo(n):
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            p=reciprocal(p,cyclo(d))
    return p

def equal_trace(sp,k,real,imag):
    m=len(sp)
    p=[0]*(4*m)
    for j,v in enumerate(sp):
        p[(4*j*k)%(4*m)]+=v
    p[0]-=real;p[m]-=imag
    reciprocal(p,cyclo(4*m))

def powers(a,im,sp):
    b=ident
    assert sum(sp)==8
    for k in range(1,len(sp)+1):
        b=mul(b,a)
        rt,it=((1,0),(0,1),(-1,0),(0,-1))[(k*im)%4]
        equal_trace(sp,k,rt*tr(b),it*tr(b))
        assert (it==0 and b==scale(ident,rt)) == (k==len(sp))

ident=matrix(lambda i,j:int(i==j))

def witness():
    J=((0,-1),(1,0));S=((0,1),(1,0));I=((1,0),(0,1))
    b=blocks(J,J,J,J);c=blocks(J,J,S,I)
    roots=[(7,8,-1),(6,8,-1),(6,8,1)]
    roots+=[(i,6,-1) for i in range(1,6) for _ in range(2)]
    rs=[reflection(*r) for r in roots]
    assert all(signed_even(a) for a in [b,c]+rs)
    val=scale(mul(b,c),-1)
    for r in rs:
        val=mul(val,r)
    assert len(rs)==13 and val==ident
    powers(b,1,SPECTRA[0]);powers(c,1,SPECTRA[1])
    for a in rs:powers(a,0,SPECTRA[2])
    # Their real fixed spaces agree with the equations x_i+sign*x_j=0.
    # x6=x8=-x8, x7=x8 and x1=...=x5=x6 prove triviality.
    print("Explicit product-one witness verified, 13 real reflections")

def other():
    d=read(); count=0
    a=d["E8"];chi=a["characters"][4]
    for sp,(re,im) in zip(a["spectra"],chi):
        equal_trace(sp,1,re,im)
    lin=[row for row in a["characters"] if row[0][0]==1 and row[25]==[1,0]]
    assert len(lin)==2
    twist=next(row for row in lin if any(x!=[1,0] for x in row))
    assert [j+1 for j,x in enumerate(a["spectra"]) if x==SPECTRA[0]
            and twist[j]==[-1,0]]==[5]
    assert [j+1 for j,x in enumerate(a["spectra"]) if x==SPECTRA[2]]==[26]
    assert a["sizes"][4]==15120 and a["sizes"][169]==453600
    print("All E8 first traces and imaginary involution verified")
    for entry in d["small"]:
        sp=entry["spectra"]
        for mat,im,seq in zip(entry["representatives"],entry["imaginary"],sp):
            powers(mat,int(im),seq)
            count+=1
        hits=[j+1 for j,x in enumerate(sp) if x==SPECTRA[1]]
        p=(entry["dim"],entry["nlines"])
        name={(1,30):"D6",(2,12):"D4"}.get(p)
        if name:
            b,c,r=CLASSES[name]
            assert hits==[c] and entry["refl_classes"]==[r-1]
            assert b-1==entry["root_class"] and entry["imaginary"][b-1]
            assert entry["spectra"]==d[name]["spectra"]
        else:assert not hits
        print("Flat",p,"orbit",entry["orbit_size"],"C classes",hits)
    assert count==166
    print(count,"proper row spectra verified on all powers")

if __name__=="__main__":
    witness()
    other()
