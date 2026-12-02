"""Jacobian tests replacing the cubic target coefficient by the octic head."""
from pathlib import Path
import sys
from bc_common import src

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"alternative"))
from normalize import addscaled,basis


def determinants(chart):
    t=[((i*i+2*i+1)%17)-8 for i in range(31)]
    def out(p):
        registers=basis(chart,[0]+p[:24])
        y=registers[-1]
        for w,b in zip(p[24:],registers):
            y=addscaled(y,b,w)
        return y
    y=out(t)
    columns=[]
    for j in range(31):
        v=t[:]
        v[j]+=101
        z=out(v)
        delta=[a-b for a,b in zip(z[:31],y[:31])]
        assert all(i%101==0 for i in delta)
        columns.append([i//101%101 for i in delta])
    before=src.det_mod(columns,101)[0]
    for j,col in enumerate(columns):
        col[3]=int(j==0)
    return before,src.det_mod(columns,101)[0]


if __name__=="__main__":
    for chart,expected in [("16x16_12x4",(76,87)),("20x12",(22,67)),("24x8",(57,75))]:
        got=determinants(chart)
        assert got==expected
        print(chart,"original / cubic slot replaced by A:",got)
