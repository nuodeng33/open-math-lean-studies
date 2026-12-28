"""A finite test on the order-50 K3 example. Python 3.10+, no packages.
The cyclotomic norm is evaluated in an integer quotient, not by rounding.
The largest dictionary in the recurrence has 352716 integer keys.
"""
from collections import Counter
from itertools import combinations
from math import factorial, prod, comb


def norm_forms(q, choices):
    # Phi_50(q). Its value need not be a prime.
    m = q**20-q**15+q**10-q**5+1
    assert m > 2*(sum(choices))**10
    assert pow(q,25,m)==m-1
    dist = {0:1}
    for a in range(1,25,2):
        if a%5==0:
            continue
        z=pow(q,a,m)
        w=pow(z,-1,m)
        diff=pow((z-w)%m,-1,m)
        row=[(1<<(4*(j-1)),((pow(z,j,m)-pow(w,j,m))*diff)%m) for j in choices]
        new={}
        for k, c in dist.items():
            for bit,u in row:
                key=k+bit
                new[key]=(new.get(key,0)+c*u)%m
        dist=new
    assert len(dist)==comb(9+len(choices),10)
    for key in dist:
        if dist[key]>m//2:
            dist[key]-=m
    return dist


def index(js):
    return sum(1<<(4*(j-1)) for j in js)


def summary():
    choices=range(1,13)
    vals=norm_forms(16,choices)
    assert [vals[index([1]*(10-r)+[5]*r)] for r in range(11)]==[1,10,25,-25,-125,15,200,0,-125,0,25]
    assert [vals[index([1]*(9-r)+[5]*r+[3])] for r in range(8)]==[10,70,75,-250,-250,325,150,-125]
    assert [vals[index([1]*(9-r)+[2]*r+[5])] for r in range(10)]==[10,-5,-60,30,110,-45,-90,20,40,5]
    assert [vals[index([1]*(10-r)+[2]*r)] for r in range(11)]==[1,0,-10,0,35,1,-50,-5,25,5,-1]
    tiny=norm_forms(32,[1,2,5,9,10,11,12])
    assert all(vals[k]==v for k,v in tiny.items())
    for j in choices:
        assert abs(vals[index([j]*10)])==(25 if j%5==0 else 1)
    count,visible=Counter(),Counter()
    top=0
    leading=None
    for k,r in vals.items():
        mu=[(k>>(4*j))&15 for j in range(12)]
        size=12-mu.count(0)
        count[size]+=1
        if r:
            visible[size]+=1
            t=5*abs(r)*prod(factorial(i) for i in mu)
            if t>top:
                top,leading=t,mu
    print("Formal multisets by number of distinct graph types")
    for s in sorted(count):
        print(s,count[s],visible[s],count[s]-visible[s])
    print("Total, nonzero, zero",len(vals),sum(visible.values()),sum(count.values())-sum(visible.values()))
    print("Largest unnormalised absolute value",top,leading)
    patterns=Counter()
    examples={}
    for i,j in combinations(choices,2):
        c=[vals[index([i]*(10-r)+[j]*r)] for r in range(11)]
        pattern=tuple(k for k,x in enumerate(c) if x==0)
        patterns[pattern]+=1
        examples.setdefault(pattern,(i,j,c))
    print("Two graph types",len(patterns))
    for pat in sorted(patterns):
        print("zeros",pat,"pairs",patterns[pat],"example",examples[pat])
    assert sum(visible.values()) == 342061 and sum(count.values()) == 352716
    assert top == 453600000
    assert patterns == Counter({():26,(1,):5,(1,3):15,(7,9):15,(9,):5})
    return vals

def components(V):
    # A multiset has between 1 and 12 occupied letters.
    from collections import deque
    units=[1<<(4*i) for i in range(12)]
    moves=tuple((w,15*w) for w in units)
    seen={}
    comp=[]
    for key in V:
        if key in seen:
            continue
        state=bool(V[key])
        queue=deque([key])
        seen[key]=len(comp)
        count,total=0,0
        while queue:
            k=queue.popleft()
            count+=1
            weights=[(k>>(4*i))&15 for i in range(12)]
            total+=factorial(10)//prod(factorial(i) for i in weights)
            if weights[4]+weights[9]==9:
                assert not state
            for w,H in moves:
                if not k&H:
                    continue
                a=k-w
                for u in units:
                    j=a+u
                    if j not in seen and bool(V[j])==state:
                        seen[j]=seen[key]
                        queue.append(j)
        comp.append((count,total,state))
    bright=sorted((n,t) for n,t,b in comp if b)
    dark=Counter(n for n,t,b in comp if not b)
    assert bright==[(11,1024),(342050,60722397700)]
    assert dark=={1:1325,2:160,3:50,4:60,6:10,1275:1,7285:1}
    assert sum(t for n,t,b in comp)==12**10
    assert all((seen[10*w]==seen[10*units[4]]) == (j in (5,10))
               for j,w in enumerate(units,1))
    print("Visible components: (multisets, ordered words)",bright)
    print("Zero components of the multiset graph:",sorted(dark.items()))
    # Weighted paths joining pure states. A shortest path changes each of
    # the ten positions once. A length-11 path has one intermediate letter.
    table=Counter()
    for i,j in combinations(range(12),2):
        x,y=units[i],units[j]
        required=int(seen[10*x]!=seen[10*y])
        zeros=[r for r in range(11) if not V[(10-r)*x+r*y]]
        assert len(zeros)>=required
        if len(zeros)>required:
            def detour(z,a,b):
                return (sum(t<=a or t>b for t in zeros)+
                        sum(not V[(9-t)*x+t*y+z] for t in range(a,b+1)))
            assert any(detour(z,a,b)==required for z in units if z not in (x,y)
                       for a in range(10) for b in range(a,10))
        table[len(zeros),required]+=1
    assert table=={(0,0):26,(2,1):20,(2,0):10,(1,0):10}
    print("Zeros on a shortest path and optimal number with one extra step",sorted(table.items()))
    x,y,z=units[0],units[4],units[2]
    # 1 -> 3, seven ordinary replacements, 3 -> 5, then the rest.
    assert all(V[(9-r)*x+r*y+z] for r in range(8))
    assert V[2*x+8*y] and not V[x+9*y] and V[10*y]
    # Replace one of the last two ones by the sum of graphs 1 and 5.
    # The adjacent mixed terms vanish but the two outer terms do not.


def residue_test(forms):
    """Which counts of the two nontrivial frequencies force a zero?"""
    groups=Counter()
    detected=Counter()
    for k,v in forms.items():
        a=sum((k>>(4*i))&15 for i in (0,3,5,8,10))
        b=sum((k>>(4*i))&15 for i in (1,2,6,7,11))
        groups[a,b]+=1
        if v:
            detected[a,b]+=1
    assert len(groups)==66
    impossible=set(groups)-set(detected)
    for (a,b),num in groups.items():
        assert num==comb(a+4,4)*comb(b+4,4)*(11-a-b)
        signed=any((a-2*i+2*b-4*j)%5==0 for i in range(a+1) for j in range(b+1))
        assert signed==bool(detected[a,b])
    assert impossible=={(0,1),(1,0),(1,1),(0,3),(3,0)}
    total=sum(groups[p] for p in impossible)
    assert total==885
    assert forms[index([1]*9+[4])]==0
    assert forms[index([1]*10)]==1
    print("Residue counts forcing zero",sorted(impossible),total)
    print("Additional zeros invisible to these counts",sum(groups.values())-sum(detected.values())-total)


def specialization_tests(forms):
    # Exact coefficients for the two different Chow representatives and
    # a bound for arbitrary graph terms, grouped by the number outside 5Z.
    r1=[forms[index([5]*(10-j)+[1]*j)] for j in range(11)]
    r10=[forms[index([5]*(10-j)+[10]*j)] for j in range(11)]
    assert r1[2]==-125 and r10[2]==125
    assert r10==[25,125,125,-250,-375,275,375,-250,-125,125,-25]
    orbit=2**10*factorial(21)//(factorial(2)*factorial(8))
    assert 5*r1[2]*factorial(2)*factorial(8)*orbit==-640000*factorial(21)
    peak=[0]*11
    for k,n in forms.items():
        mu=[(k>>(4*j))&15 for j in range(12)]
        r=10-mu[4]-mu[9]
        peak[r]=max(peak[r],5*abs(n)*prod(factorial(t) for t in mu))
    assert peak==[453600000,0,50400000,6300000,17280000,4680000,10800000,
                  5400000,10080000,18144000,18144000]
    assert all(225*(peak[0]-peak[r])>=(196+2*r)*peak[0] for r in range(1,11))
    cover=[1,2,3,4,5,8]
    for k in range(6,11):
        cover.append((5*cover[-1]+3)//4)
    assert cover[9:]==[22,28]
    matchings=factorial(21)//(2**10*factorial(10))
    lhs=225*5*2**10*factorial(10)+((cover[10]-1)*196+2*10*cover[9])*peak[0]
    unit=225*peak[0]
    assert 66*unit<lhs<=67*unit
    assert 67*1024*matchings==943312699929600
    print("Two degree-two coefficients, orbit size",r1[2],r10[2],orbit)
    print("Maximum absolute I by number of exponents not divisible by five",peak)
    print("Matching count, base test, conditional centre",matchings,67,67*1024*matchings)


from functools import cache
from itertools import product

@cache
def cost(t, skip):
    if len(t) == 1:
        return 0 if skip else (0, 1, 2, 2, 1)[t[0] % 5]
    n = len(t)//2
    def add(a, b):
        return tuple((x+y) % 5 for x, y in zip(a, b))
    return min(
        cost(y, skip) + 2*cost(add(y, t[:n]), False)
                      + 2*cost(add(y, t[n:]), False)
        for y in product(range(5), repeat=n)
    )


def five_value_tests():
    rows = []
    for skip in [False, True]:
        for k in [1,2]:
            row=[]
            t=(k,)
            for _ in range(3):
                t = t + tuple(-x % 5 for x in t)
                row.append(cost(t,skip))
            rows.append(row)
    assert rows==[[4,12,28],[4,10,34],[4,12,28],[2,8,32]]
    H=lambda x,y:2*(x+x**3-3*x*y*y+x*y+2*x*y*(x*x-y*y)) % 5
    tab=[[H(x,y) for y in range(5)] for x in range(5)]
    assert tab == [[0,0,0,0,0],[4,0,0,0,1],[0,1,0,4,0],[0,4,0,1,0],[1,0,0,0,4]]
    for x,y in product(range(5),repeat=2):
        assert ((x+2*y)**3-(x**3-3*x*y*y)-3*(y**3-3*x*x*y))%5==0
        avg=sum(H(i*a*c,j*b*c)!=0 for i,j in [(x,y),(y,x)]
                 for a,b in product([1,-1],repeat=2) for c in [1,2,3,4])
        assert avg<=8*((x!=0)+(y!=0))
    assert 223*225*125 < 1024*5*225+(196*194+2*1520)*125 <=224*225*125
    assert 209*125*9<25*1024*9+8*5*125<=210*125*9
    print("Costs for dimensions one to three:",rows)
    print("Reduced two-input test:",tab)
    print("Conditional lower bound",210*1024*13749310575)


def repair(V):
    units=[1<<(4*i) for i in range(12)]
    chosen=set()
    prescribed=set()
    for k,c in V.items():
        if c:
            continue
        menu=0
        for j,w in enumerate(units):
            if k&(15*w):
                ok=sum(1<<i for i,q in enumerate(units) if V[k-w+q])
                prescribed.add(ok)
                menu|=ok
        chosen.add(menu)
    for required,m,n in [(chosen,3,70),(prescribed,8,150)]:
        for size in (m-1,m):
            legal=[]
            for a in combinations(range(12),size):
                t=sum(1<<j for j in a)
                if all(t&s for s in required):
                    legal.append(tuple(i+1 for i in a))
            assert len(legal)==(n if size==m else 0)
        print("Minimal menus",m,"number",n,"first",legal[0])


if __name__=='__main__':
    forms=summary()
    residue_test(forms)
    specialization_tests(forms)
    five_value_tests()
    components(forms)
    repair(forms)
