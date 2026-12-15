# Check: G(b)=sum_x chi(x(x+h)) e(bx/p) equals e(-h b /(2p)) * S(1, h^2 b^2/16; p) for p = 1 mod 4 (heuristic remark in results_round5.md §4).
import cmath, math
def leg(p):
    sq={x*x%p for x in range(1,p)}; return [0]+[1 if x in sq else -1 for x in range(1,p)]
e=lambda x,p: cmath.exp(2j*math.pi*x/p)
worst=0
for p in [101,113,197]:
    chi=leg(p); inv=lambda t: pow(t,p-2,p)
    for h in [1,3,7]:
        for b in range(p):
            G=sum(chi[x*(x+h)%p]*e(b*x,p) for x in range(p))
            c=(h*h*b*b*inv(16))%p
            K=sum(e(t+c*inv(t),p) for t in range(1,p))
            pred=e(-h*b*inv(2),p)*K
            worst=max(worst,abs(G-pred))
print("max |G - e(-hb/2p) S(1,h^2b^2/16)| =",worst)
