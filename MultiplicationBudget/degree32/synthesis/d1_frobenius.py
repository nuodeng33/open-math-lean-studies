"""Two regular 820-point fibres at one prime have opposite Frobenius signs."""
import json
from pathlib import Path
from flint import nmod_poly
import d1_native_rur as native


def data(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def cycle_type(doc):
    p=doc["p"]
    f=nmod_poly([1],p)
    for entry in doc["entries"]:
        f*=nmod_poly(entry["modulus"],p)
    assert f.degree()==820 and f.gcd(f.derivative()).degree()==0
    factors=f.factor()[1]
    assert all(m==1 for _,m in factors)
    degrees=sorted(g.degree() for g,m in factors)
    sign=(-1)**(820-len(degrees))
    assert pow(int(f.discriminant()),(p-1)//2,p)==sign%p
    return degrees,sign


def main():
    first=data("d1-820-rur.json")
    second=data("d1-frobenius-rur.json")
    assert first["p"]==second["p"]==65521
    assert all((b-a)%65521==(7 if j==17 else 0)
               for j,(a,b) in enumerate(zip(first["Y"],second["Y"])))
    for doc,expected in ((first,-1),(second,1)):
        native.doc=doc
        native.check()
        degrees,sgn=cycle_type(doc)
        assert sgn==expected
        print("Cycle degrees",degrees,"sign",sgn)


if __name__=="__main__":
    main()
