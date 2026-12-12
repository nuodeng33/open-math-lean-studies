"""No integral tail with a fifth head. Exact, bounded rational ideal computation."""
from reflection_free_rows import rows,section,fmpq_mpoly_ctx


def generate():
    ring=fmpq_mpoly_ctx.get(('d','f','t','c','s','r'))
    d,f,t,c,s,r=ring.gens()
    zero=ring.constant(0)
    one=ring.constant(1)
    Y=[zero]*32+[one]
    # alpha*h=P11=0 in the limit. h=0. Only the seven remainder rows
    # are used. Once P11=0, D does not involve alpha.
    T,V,W,L,P,h=section(Y,zero,zero,d,f,one,zero)
    assert h==P[11]==L[3]==0 and W[2]==W[1]==0
    D,C8,out=rows(Y,zero,zero,d,f,one,zero,t,zero,c,s,r)
    assert out[0]==2*f/3
    assert out[4]==2*r*s-2*f*(d*d+t)/3-one/27
    assert out[8].derivative(3)==-2*(2*d*s+f*(d*d+t))-one/3
    return out[4:]


def insert(basis,row):
    # Each normalized pivot still belongs to the original ideal. New rows are
    # formed by subtracting scalar multiples, never by dividing by a variable.
    while row:
        mon=max(row,key=lambda m:(sum(m),m))
        coeff=row[mon]
        if mon not in basis:
            r={i:v/coeff for i,v in row.items()}
            basis[mon]=r
            return mon,r
        for i,k in basis[mon].items():
            value=row.get(i,0)-k*coeff
            if value:
                row[i]=value
            else:
                row.pop(i,None)
    return None


def unit_proof():
    basis={}
    todo=[]
    for pp in generate():
        row={tuple(map(int,m)):v for m,v in pp.to_dict().items()}
        assert max(map(sum,row))<=6
        result=insert(basis,row)
        assert result is not None
        todo.append(result)
    # At most binomial(12,6)=924 distinct pivots. Skip degree-6 multiples.
    while todo:
        new=[]
        for mon,poly in todo:
            if sum(mon)>=6:
                continue
            for j in range(6):
                row={k[:j]+(k[j]+1,)+k[j+1:]:v for k,v in poly.items()}
                result=insert(basis,row)
                if result:
                    if not any(result[0]):
                        assert result[1]=={(0,)*6:1}
                        print('Exact QQ unit from the seven full remainder rows, degree <=6, pivots',len(basis))
                        return
                    new.append(result)
        todo=new
    raise AssertionError('No constant found')


if __name__=='__main__':
    unit_proof()
