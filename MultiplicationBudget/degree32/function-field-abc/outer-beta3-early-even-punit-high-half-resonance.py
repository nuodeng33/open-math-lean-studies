from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
q0=Q(1,2)
D=expand(S.subs(q,q0))
zh=solve([z.subs(q,q0),w.subs(q,q0)], [Hh,Kh])
H0,K0=(factor(zh[x]) for x in [Hh,Kh])
assert all(cancel(f.subs(q,q0).subs({Hh:H0,Kh:K0},simultaneous=True))==0 for f in [z,w])
fix={a:1,q:q0,Hh:H0,Kh:K0}
i0=E.subs({a:1,q:q0})
t0=factor(solve(i0-i,t)[0])
assert cancel(i0.subs(t,t0)-i)==0
rh=factor(R.subs(fix,simultaneous=True))
jh=factor(J.subs(fix,simultaneous=True).subs(t,t0))
print('269 fixed',q0,'D',D,'H',H0,'K',K0,'t',t0,'V',rh,'J',jh,flush=True)
L=[expand(g.subs(a,1)) for g in (e6,e10)]
pcols=[factor(cancel(g.subs(a,1)).as_numer_denom()[0]) for g in Hmix*Matrix([H0,K0,jh,rh])+src]
za=symbols('za')
p1=L[1].coeff(b)
assert p1==2*i-6*l-6*r+12
b1=-L[1].subs(b,0)/p1
# Quotient by the nonzero b pivot, in only three free residue coordinates.
raw_polys=[f for f in Hmix*Matrix([H0,K0,jh,rh])+src]
guard0=Poly(p1*D*(l+2),i,l,r,domain=QQ)
for f in [*raw_polys,*[f.subs(b,b1) for f in [L[0],*raw_polys]]]:
    d0=Poly(cancel(f.subs(a,1)).as_numer_denom()[1],i,l,r,domain=QQ)
    while d0.total_degree()>0:
        g0=d0.gcd(guard0)
        assert g0.total_degree()>0
        d0=d0.exquo(g0)
R1=[factor(cancel(f.subs(b,b1)).as_numer_denom()[0]) for f in [L[0],*pcols]]
print('269 nonzero b pivot degrees', [Poly(f,i,l,r).total_degree() for f in R1],flush=True)

# Put the nonzero b-pivot itself in a coordinate; denominators may only
# involve this coordinate, the proven odd-place quadratic, and l+2.
u0=symbols('u0')
im=(u0+6*l+6*r-12)/2
assert expand(p1.subs(i,im))==u0
variables=(u0,l,r)
conditions=[Poly(expand(f.subs(i,im)),*variables,domain=QQ).clear_denoms()[1].primitive()[1] for f in R1]
guard=Poly(u0*D*(l+2),*variables,domain=QQ)
reduced=[]
for f0 in conditions:
    while True:
        gd=f0.gcd(guard)
        if gd.degree()<=0: break
        f0=f0.exquo(gd)
    reduced.append(f0.monic())
print('270 reduced degrees/terms',[(f.total_degree(),len(f.terms())) for f in reduced],flush=True)
for f in reduced: print('270 leading',f.LM(order='grevlex'),flush=True)
# Keeping three variables instead of adjoining a guard inverse frequently
# produces a tiny basis. Use it only if guard power reduces exactly to zero.
Gb=groebner(reduced,*variables,domain=QQ,order='grevlex',method='buchberger')
print('270 unsaturated rational basis',len(Gb),[f.total_degree() for f in Gb.polys],flush=True)
assert [f.total_degree() for f in Gb.polys]==[3,1]
assert Gb.reduce(guard.as_expr())[1]==0
print('270 exact guard power certificate 1')
print('270: all high-e double-unit q=1/2 residues excluded using 268 and 269.')
