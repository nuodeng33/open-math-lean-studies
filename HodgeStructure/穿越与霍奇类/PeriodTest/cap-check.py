"""Integral composition cross-check. Verify the commuting relation without row reduction."""
from pathlib import Path
import runpy
from collections import Counter
from itertools import combinations_with_replacement
ctx=runpy.run_path(str(Path(__file__).with_name('cap-forms.py')))
add,drow,one_mul,bases,select=(ctx[x] for x in ('add','drow','one_mul','bases','select'))

def cell(d,t,neg):
    data=select(d,6)
    count=0
    for base in bases(d*t,neg):
        for a,b in combinations_with_replacement(data,2):
            check=Counter()
            for x,y in ((a,b),(b,a)):
                for c,u in drow(t,neg,x,base):
                    check[add(u,y)]+=c
                for v,w in one_mul(neg,x,base):
                    for c,u in drow(t+1,neg,y,w):
                        check[u]-=v*c
            if any(check.values()):raise ValueError((d,t,neg,base,a,b,dict(check)))
            count+=1
    return count

print('integral commuting equations',sum(cell(d,4,s) for d in (5,7) for s in (False,True)))
