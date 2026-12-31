from math import isqrt
if not __debug__:raise RuntimeError("checks require ordinary Python")
p=1009
roots={x*x%p:x for x in range(1,p//2+1)}
assert all(p%q for q in range(2,isqrt(p)+1))
pts=list(range(8))
def ker(m,n):
    a=[row[:] for row in m]
    k=0
    piv=[]
    for j in range(n):
        r=next((i for i in range(k,len(a)) if a[i][j]%p),None)
        if r is None: continue
        a[r],a[k]=a[k],a[r]
        u=pow(a[k][j],-1,p)
        a[k]=[x*u%p for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]%p:
                a[i]=[(x-a[i][j]*y)%p for x,y in zip(a[i],a[k])]
        piv.append(j)
        k+=1
    vec=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n
            v[j]=1
            for i,k in enumerate(piv): v[k]=-a[i][j]%p
            vec.append(v)
    return vec

pairs=[(i,j) for i in range(8) for j in range(i+1,8)]
def ell(i,j,k):
    return (pts[k]-pts[i])*(pts[k]-pts[j])%p

def eq(d,signs):
    m=[]
    for k,(i,j) in enumerate(pairs):
        if (i^j)==1:continue
        row=[0]*(8*d)
        row[i*d:(i+1)*d]=[roots[ell(i,j,i^1)]*pts[j]**a%p for a in range(d)]
        row[j*d:(j+1)*d]=[signs[k]*roots[ell(i,j,j^1)]*pts[i]**a%p for a in range(d)]
        m.append(row)
    return m

def vecs(basis,i,j):
    return [sum(v[4*i+k]*pts[j]**k for k in range(4))%p for v in basis]
def dot(x,y):return sum(a*b for a,b in zip(x,y))%p

def matrix(signs,us):
    assert not ker(eq(3,signs),24)
    b=ker(eq(4,signs),32)
    assert len(b)==8
    terms=[]
    for i,j in pairs:
        x=vecs(b,i,j);y=vecs(b,j,i)
        assert any(x) and any(y)
        pnt=[pts[i]*pts[j],-pts[i]-pts[j],1]
        terms.append([t*(dot(x,u)*y[a]+dot(y,u)*x[a])%p
                     for t in pnt for u in us for a in range(8)])
    return b,terms


signs=[-1,-1,1,-1,-1,1,-1,1,1,1,1,-1,-1,1,-1,1,1,1,-1,1,1,1,-1,1,1,-1,-1,-1]
us=[[975,20,576,908,298,216,201,51],[61,641,865,374,284,289,195,770]]
basis, jac=matrix(signs,us)
m=eq(3,signs)
n=eq(4,signs)
assert all(dot(v,y)==0 for v in basis for y in n)
assert len(ker(basis,32))==24
assert len(ker(jac,48))==20
assert len(ker(n,32))==8

def transpose(a):
    return list(map(list,zip(*a)))
def submatrix(a,cols):
    return [[row[j] for j in cols] for row in a]
def independent_columns(a):
    # Column rank profile by freely skipping dependent columns.
    cs=[]
    for k in range(len(a[0])):
        if not ker(submatrix(a,cs+[k]),len(cs)+1):
            cs.append(k)
    return cs
def right_inverse_transpose(a):
    h=len(a);assert all(len(row)==h for row in a)
    b=[]
    for j in range(h):
        eqs=[row+[int(i==j)] for i,row in enumerate(a)]
        (sol,)=ker(eqs,h+1)
        assert sol[-1]==1
        b.append([(-x)%p for x in sol[:-1]])
    assert all(dot(row,col)==int(i==j) for i,row in enumerate(a) for j,col in enumerate(b))
    return b
cols=independent_columns(jac)
idcols=[next(j for j,col in enumerate(transpose(basis)) if col==[int(i==k) for k in range(8)]) for i in range(8)]
mInv=right_inverse_transpose(m)
jminor=submatrix(jac,cols)
jInv=right_inverse_transpose(jminor)
bminor=submatrix(basis,idcols)
assert all(x==int(i==j) for i,row in enumerate(bminor) for j,x in enumerate(row))
glue=[(i,j,roots[ell(i,j,i^1)],(signs[k]*roots[ell(i,j,j^1)])%p)
      for k,(i,j) in enumerate(pairs) if (i^j)!=1]
assert len(glue)==24
print("gluing",glue)
print("independent columns of the section basis",idcols)
print("independent tangent columns",cols)
print("PASS ranks for K, L equations, L basis, extension",24,24,8,len(cols))

from math import prod

def tangent_row(indices):
    result=[0]*48
    for i in indices:
        x=vecs(basis,i,i)
        wt=pow(prod((j-i)**2 for j in pts if j not in (i,i^1))*prod(i-k for k in indices if i!=k),-1,p)
        terms=[t*dot(x,u)*x[a]*wt%p for t in [i*i,-2*i,1] for u in us for a in range(8)]
        result=[(a+b)%p for a,b in zip(result,terms)]
    return result

tangent=tangent_row(range(6))
m29=jac+[tangent]
cols29=independent_columns(m29)
minor29=submatrix(m29,cols29)
inv29=right_inverse_transpose(minor29)
weights=[pow(prod((j-i)**2 for j in pts if j not in (i,i^1)) * prod(i-k for k in range(6) if k!=i),-1,p)
         for i in range(6)]
print("weights",weights)
print("independent columns after the conic equation",cols29)
assert len(cols29)==29
print("PASS augmented rank",len(cols29))
