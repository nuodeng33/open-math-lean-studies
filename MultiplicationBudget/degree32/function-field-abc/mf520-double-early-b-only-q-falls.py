#!/usr/bin/env python3
"""Bounded b-only angular systems plus strict faster-t q slope."""
from pathlib import Path
import sys
from sympy import expand, groebner, QQ, sympify
p0=Path(__file__).resolve().parent
code=(p0/'mf517-double-early-geometric-poles.py').read_text()
exec(code[:code.index('for key,reg in regs:\n    for label')])
S={p:0,r:0,b:1}
def form(g,n):
    return sum(c*q**j*t**k0 for (m,(j,k0)),c in g.items() if m==n)
def B(tag,low,sub,var):
    g=tables[tag]
    H=[form(g,n) for n in [17,18,23,19,15]]
    return groebner([expand(sympify(z).subs(S).subs(sub)) for z in low+H],*var,domain=QQ,order='grevlex')
var=(q,t,r,b,a,l,i,v,h,k)
def van(G,*rows):
    assert all(G.reduce(z)[1]==0 for z in rows)
# At least one of h,k is nonzero. In the equality case the even
# triple cannot be scaled independently, so do not normalize it.
G=B('lt',lo_lt,{k:1},var); assert list(G)==[1]
G=B('lt',lo_lt,{h:1},var); van(G,k**2,t**2)
# q vanishes on solutions: with k=0 the relation is q²+t/20=0.
van(G,k*q/10+q**2+t/20)
print('bounded 2sigma<e: h nonzero, k=q=t=0',flush=True)

G=B('eq',lo_eq,{k:1},var); assert list(G)==[1]
G=B('eq',lo_eq,{h:1},var); van(G,k**2,i**2,t,q+(3*k-i)/10,v-3*l+2-a*i)
print('bounded 2sigma=e: h nonzero, k=i=q=t=0, v=3hl-2h^3',flush=True)

for odd in (h,k):
    for even in (a,l,i):
        G=B('gt',lo_gt,{odd:1,even:1},var)
        if list(G)==[1]:continue
        A,L,I,H,K=[z.subs({odd:1,even:1}) for z in (a,l,i,h,k)]
        van(G,q**2,I,(K*L)**2,t*K,t*L,v-3*(A*K+H*L))
        print('bounded 2sigma>e survivors',odd,even,
              'q=i=0, kl=kt=lt=0, v=3(ak+hl)',flush=True)

# The only remaining geometrically unbounded case from 517 has
# nonzero a,h and k=l=i=v=p=r=0 in the strict mixed row.
g=tables['gt']
unbounded=expand(form(g,23).subs({p:0,r:0,k:0,l:0,i:0,v:0}))
assert unbounded==-80*a*h*q
print('strict faster-t exception: H23 forces v(q)>0, even without assuming q integral',flush=True)
print('MF25_B_ONLY_ALL_RATES_q_FALLS_CERTIFICATE_OK',flush=True)
