"""Reconstruct the 63-dimensional differentials of two cyclic polynomial maps.
The maps differ in the allowed changes of the three plane coordinates.
"""
from math import isqrt
if not __debug__:raise RuntimeError("checks require ordinary Python")
p=1009
assert all(p%q for q in range(2,isqrt(p)+1))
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



def derivative(w,n,mods=(False,False)):
    cols=[]
    for h in range(6):
        for i in range(n):
            col=[]
            for a in range(6):
                for b in range(a,6):
                    for k in range(3):
                        def value(j):
                            return w[(i+1)%n][j]*i**k+w[(i-1)%n][j]*((i-1)%n)**k
                        col.append(int(h==a)*value(b)+int(h==b)*value(a))
            cols.append(col)
    def term(i,a,b):return w[i][a]*w[(i+1)%n][b]+w[i][b]*w[(i+1)%n][a]
    if mods[0]:
        for x in range(3):
            for y in range(3):
                cols.append([int(y==k)*sum(term(i,a,b)*i**x for i in range(n))
                              for a in range(6) for b in range(a,6) for k in range(3)])
    if mods[1]:
        cols.append([term(n-1,a,b)*[0,1,2*(n-1)][k]
                              for a in range(6) for b in range(a,6) for k in range(3)])
    return cols
def rank(t):return len(t[0])-len(ker(t,len(t[0])))

w9=[[1,0,0,0,0,0],[-1,1,0,1,0,0],[1,0,1,0,0,0],[1,0,0,1,0,0],[0,0,1,0,1,0],[0,0,0,0,0,1],[0,0,0,0,1,-1],[0,1,0,0,0,0],[0,0,1,0,0,0]]
w11=[[1,0,0,0,0,0],[0,1,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,2,0],[0,0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,1,-1,0,0],[0,1,0,0,0,0],[1,0,0,0,0,-1]]

def inversion(table):
    n=len(table)
    a=[row[:]+[int(i==j) for j in range(n)] for i,row in enumerate(table)]
    det=1
    for i in range(n):
        j=next(k for k in range(i,n) if a[k][i]%p)
        if i!=j:
            a[i],a[j]=a[j],a[i]
            det=-det
        det=det*a[i][i]%p
        u=pow(a[i][i],-1,p)
        a[i]=[x*u%p for x in a[i]]
        for j in range(n):
            if i!=j and a[j][i]%p:
                a[j]=[(x-a[j][i]*y)%p for x,y in zip(a[j],a[i])]
    inv=[[a[i][n+j] for i in range(n)] for j in range(n)]
    assert all(sum(x*y for x,y in zip(row,col))%p==int(i==j)
               for i,row in enumerate(table) for j,col in enumerate(inv))
    return det,inv

def check(w,mods):
    n=len(w)
    table=derivative(w,n,mods)
    assert rank(w)==6 and rank(table)==63
    if n==9:
        table.pop(62)
    table=table[:63]
    det,inv=inversion(table)
    print("n",n,"63 by 63 determinant modulo",p,det)
    codes=[sum(x*p**i for i,x in enumerate(row)) for row in inv]
    return codes

if __name__=='__main__':
    code9=check(w9,(True,True))
    code11=check(w11,(False,False))
