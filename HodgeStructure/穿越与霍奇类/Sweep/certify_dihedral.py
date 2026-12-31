"""Exact finite certificate for three marked pairs at an odd degree.
No period arithmetic. A row connects two states, or kills one state.
Usage: python certify_dihedral.py 5 7 9 11
"""
from itertools import product
from collections import defaultdict
from math import gcd
from sys import argv

def weight_reps(d):
    units=[a for a in range(1,d) if gcd(a,d)==1]
    signs=sorted({min(i,d-i) for i in units})
    def canonical(w):
        return min(tuple(sorted(min(t*u%d,-t*u%d) for u in w)) for t in signs)
    return sorted({canonical((1,a,b)) for a,b in product(signs,repeat=2)})

def check(d,w):
    L=d-2
    cnt,live,nblocks,steps=0,0,0,0
    for x,y in product(range(2*L+1),repeat=2):
        z=3*L-x-y
        if z<0 or z>2*L:continue
        balanced=x==y==z
        buckets=defaultdict(lambda: ([[],[]],[[],[]]))
        for a,b,c in product(range(x+1),range(y+1),range(z+1)):
            r=(a*w[0]+b*w[1]+c*w[2])%d
            parity=(a+b+c)%2
            invalid=max(a,b,c,x-a,y-b,z-c)>L
            buckets[r][invalid][parity].append((a,b,c))
            cnt+=int(not invalid)
        if balanced and len(buckets)!=d:raise AssertionError('missing charge')
        for r,(todo,stack) in buckets.items():
            if not (todo[0] or todo[1]):continue
            nblocks+=1
            if balanced:
                live+=len(todo[0])+len(todo[1])
                bit=0 if todo[0] else 1
                stack[bit].append(todo[bit].pop())
            elif not (stack[0] or stack[1]):
                raise AssertionError(('no border',d,w,(x,y,z),r))
            while (todo[0] or todo[1]) and (stack[0] or stack[1]):
                bit=0 if stack[0] and (todo[1] or not stack[1]) else 1
                i,j,k=stack[bit].pop()
                keep=[]
                for a,b,c in todo[1-bit]:
                    if (abs(i-a)+abs(j-b)+abs(k-c)<=d and
                        abs(i+a-x)+abs(j+b-y)+abs(k+c-z)<=3*L-d):
                        stack[1-bit].append((a,b,c))
                        steps+=1
                    else:keep.append((a,b,c))
                todo[1-bit]=keep
            if todo[0] or todo[1]:
                raise AssertionError(('disconnected',d,w,(x,y,z),r,todo[0][:1],todo[1][:1]))
    if live!=(d-1)**3 or steps!=cnt-d:raise AssertionError('totals')
    print('PASS',d,w,'nodes',cnt,'balanced',live,'eliminated',steps,'groups',nblocks,flush=True)

if __name__=='__main__':
    for d in map(int,argv[1:] or [5,7,9,11]):
        if d<5 or d%2==0:raise ValueError(d)
        for w in weight_reps(d):check(d,w)
