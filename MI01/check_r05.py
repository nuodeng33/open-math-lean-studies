"""MI-01 R05 numerical stress test only, not a proof. Requires mpmath."""
import mpmath as mp
mp.mp.dps = 110
F = mp.mpf

def g(t,y):
    # f(exp(-ty)) - 1 = exp(-3y)*g(t,y), avoiding cancellation at tiny ratios.
    e = t - 3
    if not y:
        return (1-e*e)/(3*t*t)
    u = -mp.expm1(-2*e*y)/e if e else 2*y
    return 2*(mp.exp(-e*y) - mp.exp(-y)*u/(-mp.expm1(-2*y)))/mp.expm1(-t*y)**2

def jets(t,y):
    a=g(t,y)
    b,c = (mp.diff(lambda u: g(t,u),y,j) for j in (1,2))
    d=(3*a-b)/t
    return a,d,(9*a-6*b+c)/(t*t)-d

exps = list(map(F, ('3','3.00000000000001','3.1','3.5','4','4.00000000000001','5','8','17','50','10000')))
bnds=[F(0)]*6
nj=ni=0
for t in exps:
    for y in map(F, ('1e-11','1e-4','.01','.2','1','4','20','100','1000')):
        jet=jets(t,y)
        for j in range(3):
            bnds[j]=max(bnds[j], abs(jet[j]))
        nj+=1
        assert all(mp.isfinite(v) for v in jet)
        if t==4:
            assert max(map(abs,jet))<F('1e-65')
        if y<1:
            continue
        a,d,_=jet
        tau = mp.exp(-t*y)
        # q=log(s/tau), including both Hermite nodes and near-coalescence.
        qq=list(map(F, ('-10000','-50','-3','-0.1','-1e-17','1e-17','0.1','1','4','50','10000')))
        qq += [t*y,2*t*y-F('1e-14'),2*t*y+F('1e-14'),3*t*y]
        # s=0 exactly, f(0)=1.
        bnds[3]=max(bnds[3],abs(a))
        bnds[4]=max(bnds[4],abs(d-a))
        ni+=1
        for q in qq:
            s = mp.exp(q-t*y)
            u = abs(t*y-q)/t
            delta = mp.exp(3*(y-u))*g(t,u)-a
            h=mp.expm1(q)
            vals=(delta/h, (delta-d*h)/(h*h), delta*tau*s/(h*(1-tau*s)))
            for j,val in enumerate(vals):
                assert mp.isfinite(val)
                bnds[3+j]=max(bnds[3+j],abs(val))
            ni+=1
print("Jets:",nj,"Interpolation triples:",ni,"Largest absolute scaled quantities:",
      [mp.nstr(v,10) for v in bnds])
assert max(bnds)<20
