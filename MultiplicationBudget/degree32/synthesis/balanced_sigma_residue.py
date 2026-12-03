"""Generate or replay the finite-field unit-ideal test for the sigma-zero chart."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from flint import nmod_mpoly_ctx

from balanced_unit_sigma_axes import axes


def system(p, b_zero=False):
    _, high, cubic, rows, mixed, cross = axes(None)
    ring = nmod_mpoly_ctx.get(("x","a","s","u","b","q"),p)
    q = ring.gen(5)
    def reduce_coeffs(f):
        assert all(not e[1] for e in f.to_dict())
        return ring.from_dict({(e[6],e[5],e[3],e[4],e[2],e[0]):
                              int(c.numerator)*pow(int(c.denominator),-1,p)%p
                              for e,c in f.to_dict().items()})

    quadratic = reduce_coeffs(high)
    B = -quadratic.subs({5:0})
    def strip(h):
        f = reduce_coeffs(h)
        assert f == f % q**2
        for _ in range(10):
            c = f.subs({5:0})
            quotient, remainder = divmod(c,B)
            if remainder:
                break
            g = f.derivative(5)+q*quotient
            assert g*q-f == quotient*quadratic
            f = g
        return f
    equations = [quadratic,reduce_coeffs(cubic)]+[strip(h) for h in [mixed,cross]+rows]
    names = "w,x,a,s,u,b,q"
    guard = "w*b*q-1"
    if b_zero:
        equations = [g.subs({4:0}) for g in equations]
        names,guard = "w,x,a,s,u,q","w*q-1"
    data = names+"\n"+str(p)+"\n"+",\n".join(str(g).replace(" ","") for g in equations)
    return (data+",\n"+guard+"\n").encode("ascii")


def double_gap_8101():
    """If the octic constant escapes its affine chart, both finite shifts
    can still have arbitrary limits. The high cubic alone excludes odd
    residue degrees in this case."""
    _, quadratic, phi, *_ = axes(None)
    prime=8101
    ring=nmod_mpoly_ctx.get(("b","q"),prime)
    b,q=ring.gens()
    def restrict(f):
        # u=v=0 and sigma=0 force s=(2-b)/6.
        return sum((int(c.numerator)*pow(int(c.denominator),-1,prime)
                    *q**e[0]*b**e[2]*((2-b)*pow(6,-1,prime))**e[3]
                    for e,c in f.subs({4:0}).to_dict().items()),ring.constant(0))
    h=restrict(quadratic).resultant(restrict(phi),0)
    assert h == 727*(q**2+4832)*(q**4+6723*q**2+186)
    assert sorted((f.degrees()[1],e) for f,e in h.factor()[1]) == [(2,1),(4,1)]


def boundary_axes_8101():
    _, quadratic, phi, *_ = axes(None)
    p=8101
    ring=nmod_mpoly_ctx.get(("s","u","q"),p)
    s,u,q=ring.gens()
    v=(30*s-10)*pow(8,-1,p)-u
    def restrict(f):
        return ring.from_dict({(e[3],e[4],e[0]):int(c.numerator)*pow(int(c.denominator),-1,p)%p
                               for e,c in f.subs({2:0}).to_dict().items()})
    P,F=restrict(quadratic),restrict(phi)
    for test,expected in [(u,q**6+7306*q**4+7709*q**2+815),
                          (v,q**6+1400*q**4+5942*q**2+948)]:
        if test==u:
            h=F.subs({1:0}).resultant(P.subs({1:0}),0)
        else:
            h=F.resultant(v,0).resultant(P.resultant(v,0),1)
        assert h/h.leading_coefficient()==expected
        assert [(r.degrees()[2],n) for r,n in h.factor()[1]]==[(6,1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime",type=int,choices=(8101,1000003))
    parser.add_argument("--b-zero",action="store_true",help="specialize b to zero and localize only q")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--emit",type=Path,metavar="INPUT")
    action.add_argument("--msolve",metavar="EXECUTABLE")
    args = parser.parse_args()
    double_gap_8101()
    boundary_axes_8101()
    data = system(args.prime,args.b_zero)
    print("Input SHA-256",hashlib.sha256(data).hexdigest(),flush=True)
    if args.emit:
        args.emit.write_bytes(data)
        return
    with tempfile.TemporaryDirectory() as tmp:
        input_path, output_path = Path(tmp)/"input", Path(tmp)/"output"
        input_path.write_bytes(data)
        subprocess.run([args.msolve,"-f",str(input_path),"-o",str(output_path),
                        "-t","1","-l","2","-s","15","-v","0","-g","1"],
                        check=True,timeout=75)
        result = output_path.read_text(encoding="ascii")
        assert re.search(r"field characteristic: +"+str(args.prime)+r"\b",result)
        assert "length of basis:      1 element" in result
        assert result.rstrip().endswith("[1]:")
    print("The computed leading ideal is (1) over the indicated prime field.")


if __name__=="__main__":
    main()
