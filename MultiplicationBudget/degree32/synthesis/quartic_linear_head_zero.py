"""Two native successive-order obstructions at d=x^12+x² and l=0."""
from flint import fmpq_mpoly_ctx
from quartic_sextic_radius import division


def main():
    ctx=fmpq_mpoly_ctx.get(('p','r','b','l','j','B','K5'))
    p,r,b,l,j,B,k5=ctx.gens();one=ctx.constant(1);zero=ctx.constant(0)
    target=3*B;original_B=B-2*l/3
    d={4:p,2:r,1:one,0:b};q,even=division([zero]*16+[one],d,6)
    source=[zero]*15
    for k,h in enumerate(q):
        for n,y in ((4,original_B+l),(2,p*k5),(0,l*r+j)):source[k+n]-=h*y
    source[14]+=target;_,odd=division(source,d,6);odd[2]-=original_B*even[4]
    rows=odd[1:]+[even[3]];centre={n:0 for n in range(5)}
    J=[[h.derivative(n).subs(centre) for n in range(5)] for h in rows]
    assert J==[[0,0,0,0,0],[3*(B-k5),0,0,0,0],[0,0,2*B,0,0],[0,0,0,-1,0],[0,0,0,0,2],[0,0,0,0,0]]
    assert [h.derivative(1).derivative(1).subs(centre)/2 for h in rows]==[0,0,0,0,0,-3]
    assert even[3]==-p**4+6*p*p*r-4*p*b-3*r*r

    ring=fmpq_mpoly_ctx.get(('A','B','D10','D7','chi','Y30','Y27'))
    A,B,D10,D7,chi,Y30,Y27=ring.gens();zero=ring.constant(0);order=6
    def jet(*v):return list(v)+[zero]*(order-len(v))
    def sub(a,b):return [x-y for x,y in zip(a,b)]
    def mul(a,b):return [sum((a[k]*b[n-k] for k in range(n+1)),zero) for n in range(order)]
    d={10:jet(0,0,D10),9:jet(0,0,0,B),7:jet(0,0,0,0,0,D7),2:jet(1)}
    yy=[jet(0) for _ in range(33)];yy[32]=jet(1);yy[30]=jet(0,0,Y30);yy[29]=jet(0,0,0,3*B);yy[27]=jet(0,0,0,0,0,Y27)
    for n in range(32,11,-1):
        for k,c in d.items():yy[n-12+k]=sub(yy[n-12+k],mul(yy[n],c))
    for n,c in ((6,jet(0,0,A)),(5,jet(0,0,0,B)),(3,jet(0,0,0,0,0,chi))):yy[n]=sub(yy[n],mul(yy[8],c))
    assert [yy[n][5] for n in (3,5,7,9,11)]+[yy[6][2]]==[0,0,-2*B*Y30-3*D7+Y27,0,0,0]
    print('Kernel is the quartic displacement; native slots 5 and 6 have zero first forcing identically.')


if __name__=='__main__':main()
