"""Exact comparisons for the cubic two-direction and geometric surface identities."""
from itertools import product, permutations
from fractions import Fraction as Q
from random import Random


def graph(T):
    I = range(len(T))
    M = [[sum(T[i][k][l]*T[j][k][l] for k,l in product(I,repeat=2)) for j in I] for i in I]
    g = [sum(T[i][j][k]*M[j][k] for j,k in product(I,repeat=2)) for i in I]
    return M,g


def setentry(T,i,j,k,x):
    for a,b,c in permutations((i,j,k)):
        T[a][b][c]=x


def empty(d):
    return [[[0]*d for j in range(d)] for i in range(d)]


def numeric_checks():
    rng=Random(21803)
    cases=0
    for m in range(7):
        n=m+2
        J=range(2,n)
        for s in range(20):
            T=empty(n)
            setentry(T,0,0,0,1)
            a=rng.randrange(1,11)
            setentry(T,0,1,1,-a)
            for i,j in product(J,repeat=2):
                if i<=j: setentry(T,0,i,j,rng.randrange(-2,3))
            for i,j,k in product(range(1,n),repeat=3):
                if i<=j<=k: setentry(T,i,j,k,rng.randrange(-4,5))
            M,g=graph(T)
            r=T[1][1][1]
            B=T[0]
            D=T[1]
            u=D[1]
            E=T
            B2=sum(B[i][j]**2 for i,j in product(J,repeat=2))
            U2=sum(u[i]**2 for i in J)
            D2=sum(D[i][j]**2 for i,j in product(J,repeat=2))
            E2=sum(E[i][j][k]**2 for i,j,k in product(J,repeat=3))
            assert M[0][1]==-a*r+sum(B[i][j]*D[i][j] for i,j in product(J,repeat=2))
            assert M[1][1]==2*a*a+r*r+2*U2+D2
            for i in J:
                assert M[1][i]==r*u[i]+2*sum(D[i][j]*u[j] for j in J)+sum(
                    D[j][k]*E[i][j][k] for j,k in product(J,repeat=2))
                for j in J:
                    assert M[i][j]==2*sum(B[i][k]*B[k][j] for k in J)+u[i]*u[j]+2*sum(
                        D[i][k]*D[k][j] for k in J)+sum(E[i][k][l]*E[j][k][l]
                        for k,l in product(J,repeat=2))
            g1= (4*a*a+r*r+4*U2+D2)*r
            g1+=sum((-2*a*B[i][j]+5*u[i]*u[j])*D[i][j] for i,j in product(J,repeat=2))
            g1+=2*sum((B[i][k]*B[k][j]+D[i][k]*D[k][j])*D[i][j]+u[i]*D[j][k]*E[i][j][k]
                for i,j,k in product(J,repeat=3))
            g1+=sum(E[i][k][l]*E[j][k][l]*D[i][j] for i,j,k,l in product(J,repeat=4))
            assert g[1]==g1
            g0=1+a*a+B2-2*a**3+2*sum(B[i][k]*B[k][j]*B[i][j]
                    for i,j,k in product(J,repeat=3))
            g0-=a*(r*r+2*U2+D2)
            g0+=sum(B[i][j]*T[i][k][l]*T[j][k][l]
                    for i,j,k,l in product(J,J,range(1,n),range(1,n)))
            assert g[0]==g0
            assert sum(M[i][i] for i in range(n))==1+3*(a*a+B2)+r*r+3*U2+3*D2+E2
            cases+=1
    print('Integer two-direction samples:',cases)


def surface_checks():
    for h in range(1,31):
        for p in range(h+1):
            t=Q(p,h)
            T=empty(3)
            setentry(T,0,0,0,1)
            setentry(T,0,1,1,t-1)
            setentry(T,0,2,2,-t)
            M,g=graph(T)
            assert all(sum(T[i][j][j] for j in range(3))==0 for i in range(3))
            assert g==[4*t*(1-t),0,0]
            assert sum(M[i][i] for i in range(3))==4-6*t+6*t*t
    print('Rational surface samples:',sum(range(2,32)))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization.')
    numeric_checks()
    surface_checks()
