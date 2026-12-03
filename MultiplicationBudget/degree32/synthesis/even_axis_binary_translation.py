"""Translation in the largest unresolved binary mixed cell."""
from flint import nmod_mpoly_ctx
from even_axis_two_adic import coefficients


def main():
    R=nmod_mpoly_ctx.get(("v","c","b","a","t","E","l","g","s","k","u"),2)
    v,c,b,a,t,e,L,g,s,k,u=X=R.gens()
    alpha=1+e
    w=(-5,-4,-3,-2,-6,2,-3,-5,-2,-4)
    T,H=coefficients()
    fs=[]
    for row,hh in zip(T,H):
        cost=[h+sum(i*j for i,j in zip(w,m)) for m,h in zip(row,hh)]
        low=min(cost)
        fs.append(R.from_dict({m+(0,):1 for m,x in zip(row,cost) if x==low}))

    Du=u**6+u**5+a*u**4+b*u**3+c*u**2+v*u+t
    translated=[v+b*u*u+u**4,c+b*u+u**4,b,a+u+u**2,Du,e,L,
                g+alpha*u**4+L*u*u+(b*alpha+L)*u,s,k+u**4+s*u*u+(s+1)*u,u]
    correction={3:u*fs[2],5:u*fs[4],6:u*u*fs[4]+u**4*fs[2]}
    assert all(f.compose(*translated)==f+correction.get(i,0) for i,f in enumerate(fs))
    assert fs[2]==(b+1)**2*(b*alpha+L)
    assert fs[7]==(b+1)*(alpha+L)
    J=v+c+a+1;P=c+a*a+a+1
    sub=list(X);sub[2]=R.constant(1)
    assert fs[0].compose(*sub)==J*(J+P**2)
    assert fs[1].compose(*sub)==J*(s+1)
    sub[8]=R.constant(1);sub[0]=c*c+c+a**4+a*a+a
    assert fs[3].compose(*sub)==P*P*((P*P+1)*alpha+L)
    assert (fs[5]+fs[6]).compose(*sub)==P*P*(alpha+L)

    sub=list(X);sub[2]=R.constant(1);sub[0]=c+a+1
    l_new=L+alpha;g_new=g+alpha*(c+a+1)
    targets={3:P*P*l_new,5:P*P*(g_new+a*l_new),6:P*P*(g_new+(a+1)*l_new),
             8:(a*a+s*s+k)*l_new+(s+1)*g_new}
    targets[9]=targets[8]
    assert all(f.compose(*sub)==targets.get(i,0) for i,f in enumerate(fs))
    print("At the weight-1666 position the marked sextic is a cubic in Y^2+Y.")
    print("All ten native equations reduce to two components and their common translation action.")


if __name__=="__main__":
    main()
