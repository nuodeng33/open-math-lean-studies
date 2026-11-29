"""Enumerate degree-32 six-gate shapes; certify lower Jacobian ranks mod p.

A modular nonzero minor certifies a lower dimension over R. An apparent
rank defect alone does not certify an upper bound.
"""
from itertools import combinations_with_replacement
from random import Random
import numpy as np


def strict_shapes():
    stack=[((0,1),(),0)]
    for turn in range(6):
        nxt=[]
        for ds,ps,count in stack:
            for i,j in combinations_with_replacement(range(1,len(ds)),2):
                d=ds[i]+ds[j]
                if d<=ds[-1] or d>32 or d*2**(5-turn)<32: continue
                # The new monic polynomial may be reduced by each old pivot:
                # there are at most d - len(ds) uncovered lower coefficients.
                nxt.append((ds+(d,),ps+((i,j),),count+min(i+j-2,d-len(ds))))
        stack=nxt
    return [(ds,ps,k+8,None) for ds,ps,k in stack]


def double_shapes():
    rows=[]
    for d in (2,4,8,16,32):
        ds=[0,1];ps=[]
        repeat=0
        for head in (1,2,4,8,16):
            i=ds.index(head)
            ps.append((i,i));ds.append(2*head)
            if 2*head==d:
                repeat=len(ps)
                ps.append((i,i));ds.insert(-1,None) # Q−P, degree below P
        rows.append((tuple(ds),tuple(ps),None,repeat))
    return rows


def jacobian(ps,duplicate,seed,p):
    rng=Random(seed)
    n=60
    B=[]
    for j in range(2):
        a=np.zeros((n,33),dtype=np.int64);a[0,j]=1;B.append(a)
    cursor=0
    def par():
        nonlocal cursor
        cursor+=1
        return cursor,rng.randrange(1,p)
    def lin(base,extra):
        f=base.copy()
        for a in extra:
            i,v=par();f+=v*a;f[i]+=a[0]
        return f%p
    def factor(i):
        return lin(B[i],B[1:i])
    for k,(i,j) in enumerate(ps):
        a,b=factor(i),factor(j)
        out=np.zeros_like(a)
        out[0]=np.convolve(a[0],b[0])[:33]%p
        for s in range(1,cursor+1):
            out[s]=(np.convolve(a[s],b[0])[:33] + np.convolve(a[0],b[s])[:33])%p
        if duplicate==k:
            B.insert(-1,(out-B[-1])%p)
        else:
            B.append(out)
    out=lin(np.zeros_like(B[0]),B)
    return out[1:cursor+1].T


def pivot_minor(A,p):
    A=A.copy()
    rows=0; columns=[]; determinant=1
    for col in range(A.shape[1]):
        hit=next((k for k in range(rows,A.shape[0]) if A[k,col]%p),None)
        if hit is None: continue
        A[[hit,rows]]=A[[rows,hit]]
        if hit!=rows:
            determinant=-determinant
        determinant=(determinant*int(A[rows,col]))%p
        A[rows]=A[rows]*pow(int(A[rows,col]),-1,p)%p
        for k in range(rows+1,A.shape[0]):
            A[k]=(A[k]-A[k,col]*A[rows])%p
        columns.append(col)
        rows+=1
        if rows==A.shape[0]:break
    return columns,determinant


def rank(A,p):
    return len(pivot_minor(A,p)[0])


def strict_bound(ds,ps):
    """Bound new coordinates using the known highest variable correction.

    The polynomial coefficients of the basis can be kept monic and zero on
    previous pivot indices. All arguments are over R and work on finite pivot
    branches; the rank test is never used to establish an upper bound.
    """
    count=8
    for k,(i,j) in enumerate(ps):
        old=ds[:k+2]
        head=ds[k+2]
        # fg - b_i b_j has degree no higher than this number because
        # normalized factors have no independent constant term.
        w=[old[i]-d for d in old[1:i]]+[old[j]-d for d in old[1:j]]
        highest=max((head-d for d in w),default=-1)
        fresh=sum(d not in old for d in range(highest+1))
        extra=min(i+j-2,fresh)
        if old==(0,1,2,4,6) and (i,j)==(4,4):
            # Only H*G can have degree >8 in (H+A)(H+B)-H^2.
            extra=min(extra,1+sum(d not in old for d in range(9)))
        count+=extra
    if ds[:5]==(0,1,2,4,8):
        levels=[1]*5
        for i,j in ps[3:]:
            levels.append(max(levels[:i+1])+max(levels[:j+1]))
        if max(levels)<=4:
            # Ten top coefficients lie in a 9-parameter polynomial chart;
            # adding all 23 free lower coefficients gives total <=32.
            count=min(count,32)
    return count


def duplicate_bound(which):
    # The position is zero-based within the chronological sequence of gates.
    # The double-2 slot is redundant; double-4 gives the full degree-four
    # span; double-8 needs four extra coordinates after the degree-four span;
    # double-16/32 stay in the degree-four algebra of the degree-eight prefix.
    return {1:25,2:29,3:31,4:32,5:32}[which]


if __name__=="__main__":
    full=[]
    for ds,ps,bound,dup in strict_shapes()+double_shapes():
        upper=strict_bound(ds,ps) if dup is None else duplicate_bound(dup)
        tests=[pivot_minor(jacobian(ps,dup,s,101),101) for s in (1,2,3,4,5)]
        seed=max(range(5),key=lambda j:len(tests[j][0]))+1
        cols,det=tests[seed-1]
        if len(cols)>upper:
            raise ArithmeticError("A rank witness contradicts the parameter bound")
        print("strict" if dup is None else "repeat",ds[2:],"factors",ps,
              "dimension <=",upper,"rank >=",len(cols))
        if upper>=33:
            if len(cols)!=33:
                raise ArithmeticError("Unclassified top-dimensional family")
            full.append(ds)
            print(f"  integer seed={seed}, columns={cols}, minor mod 101={det}")
    if len(full)!=3:
        raise ArithmeticError("Unexpected number of full-dimensional families")
