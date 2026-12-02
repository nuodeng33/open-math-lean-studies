"""Height obstruction for attempts to identify the index-eleven residue fields."""
from flint import fmpz_mat
from even_axis_angular import angular


def lift(point):
    p=29
    x=list(point)
    m=p
    for _ in range(8):
        nn=m*m
        inv=lambda a:pow(int(a),-1,nn)
        f,_=angular(x,nn,inv)
        assert all(v%m==0 for v in f)
        matrix=[[] for _ in f]
        for j in range(5):
            y=x[:]
            y[j]+=m
            v,_=angular(y,nn,inv)
            for row,g,h in zip(matrix,v,f):
                assert (g-h)%m==0
                row.append(((g-h)//m)%m)
        for row,v in zip(matrix,f):
            row.append(-(v//m)%m)
        for j in range(5):
            i=next(i for i in range(j,5) if matrix[i][j]%p)
            matrix[i],matrix[j]=matrix[j],matrix[i]
            unit=pow(matrix[j][j],-1,m)
            matrix[j]=[v*unit%m for v in matrix[j]]
            for k,row in enumerate(matrix):
                if k!=j:
                    a=row[j]
                    matrix[k]=[(v-a*b)%m for v,b in zip(row,matrix[j])]
        x=[v+m*row[-1] for v,row in zip(x,matrix)]
        m=nn
    assert not any(angular(x,m,lambda a:pow(int(a),-1,m))[0])
    return x,m


def height_bound(x,m):
    n=17
    rows=[[m]+[0]*(n-1)]
    for i in range(1,n):
        r=[0]*n
        r[0]=-pow(x,i,m)
        r[i]=1
        rows.append(r)
    basis=fmpz_mat(rows).lll()
    # Membership and covolume certify exactly the original congruence
    # lattice, independently of which reduction algorithm proposed the basis.
    for row in basis.tolist():
        assert sum(int(b)*pow(x,i,m) for i,b in enumerate(row))%m==0
    assert abs(basis.det())==m
    gram=(basis*basis.transpose()).tolist()
    previous=1
    for k in range(1,n+1):
        current=fmpz_mat([row[:k] for row in gram[:k]]).det()
        assert current>17*2**128*previous
        previous=current


def main():
    for point in ((5,6,18,24,9),(25,13,28,26,18)):
        x,m=lift(point)
        assert m==29**256
        for value in (x[0],x[3]):
            height_bound(value,m)
    print("Both simple lifted angles: neither S nor w satisfies an integer polynomial of degree <=16 and height <=2^64.")


if __name__=="__main__":
    main()
