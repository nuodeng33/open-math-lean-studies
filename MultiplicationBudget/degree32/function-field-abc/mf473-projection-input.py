import gzip,json,sys
from math import gcd
from functools import reduce
rows=json.loads(gzip.open(sys.argv[1],'rb').read())
print(3)
for j in (0,3,4):
    row=rows[j]
    g=reduce(gcd,(int(c) for _,_,c in row))
    S=[(i,k,int(c)//g%23) for i,k,c in row if int(c)//g%23]
    print(len(S),max(i for i,k,c in S),max(k for i,k,c in S))
    for i,k,c in S: print(i,k,c)
