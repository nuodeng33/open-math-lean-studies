from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
# Both normalizations, independently of high rows.
for norm in ({a:0,l:1},{a:1}):
    E6,E10=[expand(f.subs(norm,simultaneous=True)) for f in [e6,e10]]
    A6,A10=[f.coeff(b) for f in [E6,E10]]
    assert list(groebner([E6,E10,A6,A10],b,i,l,r,domain=QQ))==[1]
print('269: the two original even rows always supply at least one b pivot.',flush=True)
E6,E10=[expand(f.subs(a,1)) for f in [e6,e10]]
I0=3*r-6+3*l
D0=-3*r*r-6*r+7
N0=6*r*r-28*r+18
assert expand(E10.subs(i,I0)-D0*l+N0)==0
assert Poly(D0,r,domain=QQ).is_irreducible
L0=N0/D0
IR=factor(I0.subs(l,L0))
A6=factor(E6.coeff(b).subs(i,I0).subs(l,L0))
assert A6!=0
BR=factor(-E6.subs(b,0).subs(i,I0).subs(l,L0)/A6)
base={a:1,i:IR,l:L0,b:BR}
assert all(cancel(f.subs(base,simultaneous=True))==0 for f in [e6,e10])
print('269: if the e10 coefficient of b vanishes, l,i,b are rational in r over every odd residue.',flush=True)
for q0 in [Q(1),Q(1,2)]:
    if q0 == 1:
        H0=-1/(4*S.subs(q,1))
    else:
        H0=-(2+3*l)/(32*S.subs(q,q0))
    K0=-(5*q0-1+l)*H0+(q0-1)/16
    assert all(cancel(f.subs(q,q0).subs({Hh:H0,Kh:K0},simultaneous=True))==0 for f in [z,w])
    T=solve(E18.subs({a:1,q:q0},simultaneous=True),t)[0]
    I=E.subs({a:1,q:q0},simultaneous=True)
    assert cancel(I.subs(t,T)-i)==0
    V0=factor(R.subs({a:1,q:q0,Hh:H0,Kh:K0},simultaneous=True))
    J0=factor(J.subs({a:1,q:q0,Hh:H0,Kh:K0},simultaneous=True).subs(t,T))
    base0={**base,Hh:factor(H0.subs(base,simultaneous=True)),Kh:factor(K0.subs(base,simultaneous=True)),
           Jh:factor(J0.subs(base,simultaneous=True)),Vh:factor(V0.subs(base,simultaneous=True))}
    pols=[Poly(cancel(z0.subs(base0,simultaneous=True)).as_numer_denom()[0],r,domain=QQ)
          for z0 in [*list(Hmix*Matrix([Hh,Kh,Jh,Vh])+src)]]
    print('269: zero b-pivot resonance',q0,'degrees', [f.degree() for f in pols],flush=True)
    G=pols[0]
    for F0 in pols[1:]:
        G=G.gcd(F0)
    print('269: zero b-pivot resonance',q0,'common factor',G.as_expr(),flush=True)
    assert G.degree()==0
print('269: both a=1 resonances are excluded on the zero e10-b-pivot locus.',flush=True)

# The remaining q=1 case, with the e10 b pivot nonzero.
q0=Q(1)
D=expand(S.subs(q,q0))
zh=solve([z.subs(q,q0),w.subs(q,q0)], [Hh,Kh])
H0,K0=(factor(zh[x]) for x in [Hh,Kh])
fix={a:1,q:q0,Hh:H0,Kh:K0}
i0=E.subs({a:1,q:q0})
t0=factor(solve(i0-i,t)[0])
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
R1=[factor(cancel(f.subs(b,b1)).as_numer_denom()[0]) for f in [L[0],*pcols]]
print('269 nonzero b pivot degrees', [Poly(f,i,l,r).total_degree() for f in R1],flush=True)
G=groebner([*R1,p1*D*(l+2)*za-1],i,l,r,za,domain=QQ,order='grevlex',method='f5b')
print('269 nonzero b-pivot GT',len(G),list(G)[:1],flush=True)
assert list(G)==[1]
print('269: all high-e double-unit q=1 residues excluded.')
