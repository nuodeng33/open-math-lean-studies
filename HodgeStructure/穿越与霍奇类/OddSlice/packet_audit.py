"""At p=11,13 enumerate outside C/B contacts with each basic support
diagram and test the two valid points (ordinary and activated). This is a
cross-check of all-supports-II, not a proof over arbitrary p.
"""
from collections import Counter, defaultdict
from itertools import combinations,product

def diagram(p,n,k,private):
    labels={};rows=[];directions=[];arm=[];R=[0]+list(range(1,n))+[0]
    labels[0]=2; U=[]
    for i in range(1,n):labels[i]=1
    nxt=n
    for i in range(n):
        U.append(list(range(nxt,nxt+p-2)))
        for j in range(p-2):labels[nxt+j]=2+j
        nxt+=p-2
        rows.append(Counter([R[i]]+U[-1]+[R[i+1]]))
        directions.append(2 if private and i==0 else 1)
    x0=U[0][0] if private else 0
    for i in range(k+1):
        vals=[a for a in range(1,p) if a!=2]+[2 if i<k else 1]
        arm.append([x0]+list(range(nxt,nxt+p-1)))
        for j,a in enumerate(vals):labels[nxt+j]=a
        nxt+=p-1;x0=nxt-1
        rows.append(Counter(arm[-1]))
        directions.append(2)
    moved={j:(v-sum(row[j]*q for row,q in zip(rows,directions)))%p for j,v in labels.items()}
    assert all(moved.values())
    use=[sum(a.values())==len(a) for a in rows]
    assert all(use[int(n==1):])
    return labels,rows,moved

def find_contacts(p,n,k,private):
    initial,rows,new=diagram(p,n,k,private)
    repeat=[sum(initial[j] for j in row)%p for row in rows]
    second=[sum(new[j] for j in row)%p for row in rows]
    # sum for B counts marked slot once, giving missing colour a
    assert repeat==([1] if n==1 else [2]+[1]*(n-2)+[2])+[2]*k+[1]
    assert second[-(k+1):]==[p-2]*k+[p-1]
    ids=defaultdict(list)
    for j,a in initial.items():ids[a].append(j)
    count=Counter()
    for r in range(1,p):
        labs=sorted({1,2,r})
        lists=[[v for h in range(2+int(z==r)) for v in combinations(ids[z],h)] for z in labs]
        for occ in product(*lists):
            loc=sum(occ,())
            if not loc:continue
            if len(loc)==1 and initial[loc[0]]==r:continue
            # Exclude cases forcing an outside single touching a single
            # in the diagram, or more than two contacts with a C.
            if any((len(t:=[j for j in loc if j in row])>2 or
                 any(initial[j] not in {r,b} for j in t))for row,b in zip(rows[int(n==1):],repeat[int(n==1):])):continue
            if n==1:
                match=[j for j in loc if j in rows[0]]
                if len(match)>1 or any(initial[j]!=r and (r!=1 or initial[j]!=2)for j in match):continue
            count['C examined']+=1
            # moment 1 of new C gives new repeated label
            r2=(r+sum(new[j]-initial[j] for j in loc))%p
            if r2==0:continue
            c=Counter([r]+[new[j] for j in loc])
            if c!=Counter([r2]+[initial[j] for j in loc]):continue
            count['C reaching second']+=1
            # Any touched value not repeated in exterior C must either be
            # repeated in every diagram row at that point, or be a special
            # frozen-pair singleton. For B only a reverse key is possible.
            valid=True
            for j in loc:
                y=new[j]
                if y==r2:continue
                for row,b in zip(rows,second):
                    if j not in row:continue
                    if len(row)<p:
                        if not(b==r2 and y==(2*b)%p):valid=False
                    elif not(y==b or (r2==b and 2*y%p==b)):valid=False
            assert not valid, (p,n,k,private,r,r2,[(j,initial[j],new[j])for j in loc])
    for s in range(p):
        capacities={y:1+int(s>0 and y==2*s%p)-int(s==y) for y in (1,2,4)}
        choices=[[v for h in range(capacities[y]+1) for v in combinations([j for j in ids[y] if not any(j in row for row in rows[:n])],h)] for y in (1,2,4)]
        for block in product(*choices):
            loc=sum(block,())
            if not loc: continue
            valid=True
            for row,b in zip(rows[n:],repeat[n:]):
                cont=[j for j in loc if j in row]
                if len(cont)>1 or any(initial[j]!=b and not (s==b and initial[j]==2*b%p) for j in cont):
                    valid=False;break
            if not valid:continue
            count['B examined']+=1
            s2=(s+sum(new[j]-initial[j] for j in loc))%p
            c=Counter([2*s%p,s2]+[new[j] for j in loc])
            if c!=Counter([2*s2%p,s]+[initial[j] for j in loc]): continue
            count['B reaching second']+=1
            for row,b in zip(rows[n:],second[n:]):
                if any(j in row and new[j]!=b and not (s2==b and new[j]==2*b%p) for j in loc):
                    valid=False;break
            assert not valid, (p,n,k,private,s,s2,loc)
    return count
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    for p in [11,13]:
        stats=Counter()
        for n,k,priv in product(range(1,5),range(4),[False,True]):
            stats.update(find_contacts(p,n,k,priv))
        print(p,stats)
