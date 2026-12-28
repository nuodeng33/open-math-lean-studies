"""Reproduce the arithmetic of notes 150-152, including both terminal tests.
The inequalities used by this recurrence are proved in the mathematical notes.
"""
from fractions import Fraction
from math import comb
from itertools import product


def delta(n):
    return 2**((n+1)//2)


def moments():
    signs = [(21-2*i,comb(21,i)) for i in range(22)]
    vals = [sum(c*x**r for x,c in signs)//2**21 for r in (0,2,4,6)]
    assert vals == [1,21,1281,126021]
    gap = [348975+35299*x*x-275*x**4+x**6-215040*x for x in range(1,22,2)]
    assert min(gap)==0 and all(x>=0 for x in gap)
    upper=Fraction(sum(c*m for c,m in zip([348975,35299,-275,1],vals)),215040)
    assert upper==Fraction(225,56) and upper<Fraction(21,5)
    print("Polynomial gap:",gap,"upper:",upper)
    # Check the numerical partition behind the row argument in nine slots.
    checked=0
    for r in product((-1,1),repeat=9):
        if abs(sum(r))!=3:
            continue
        assert sorted([r.count(1),r.count(-1)])==[3,6]
        for a in range(9):
            assert abs(sum(r)-2*r[a])!=3
            for b in range(a):
                if r[a]==r[b]:
                    assert abs(sum(r)-2*r[a]-2*r[b])!=3
        checked+=1
    assert checked==168
    print("Unbalanced rows tested:",checked)


def obstruction(n,k,t,strong):
    m=delta(n)*k
    if t>=2 and k%2:
        if n%2==0:
            return "even length"
        if n>k*k:
            return "orthogonality"
        if (n,k)==(9,3):
            return "6 vs 3"
        if strong and t>=4 and n>k*k-8:
            h=k*k-n
            if k*k*h<4*(comb(n,2)-n*h):
                return "triple count"
    if 2*sum(comb(n-1,j) for j in range(t//2+1)) > m:
        return "Rao"
    l=t+2
    if 2*l>n and 2**n*(2*l-n)>m*2*l:
        return "adjacency"
    if (n,k)==(21,5) and t>=6:
        return "sixth moment"
    return None


def run(strong):
    print("Extra triple test:",strong)
    lo=[0,1,2]
    order=[0,0,0]
    for n in range(3,22):
        parts = [(i,n-i) for i in range(1,n//2+1)]
        costs = {(i,j):lo[i]*lo[j]*delta(i)*delta(j)//delta(n) for i,j in parts}
        for i,j in parts:
            assert costs[i,j]*delta(n)==lo[i]*lo[j]*delta(i)*delta(j)
        ps=min(costs.values())
        s=lo[n-2]
        t=min(order[n-2]+2,2*((n-1)//2))
        obs=obstruction(n,s,t,strong)
        a=s+int(obs is not None)
        k=min(ps,a)
        levels=[]
        if a==k:
            levels.append(t if not obs else 0)
        if ps==k:
            for i,j in parts:
                if costs[i,j]==ps:
                    levels.append(min(order[r] for r in (i,j) if r>1))
        lo.append(k)
        order.append(min(levels))
        print(n,s,ps,t,obs or "keep","->",k,order[-1])
    assert lo[1:19]==[1,2,2,2,2,3,3,4,4,4,4,4,4,5,5,6,5,6]
    assert order[1:19]==[0,0,0,2,2,0,0,0,0,2,2,4,4,0,0,0,2,2]
    assert lo[19:]==([6,6,6] if strong else [5,6,6])
    assert order[19:]==([0,4,2] if strong else [4,4,0])
    assert lo[21]*delta(21)==12288


if __name__=="__main__":
    moments()
    run(False)
    run(True)
