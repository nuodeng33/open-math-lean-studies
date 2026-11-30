"""Verify the supplied coefficient samples on distinct simple points of the normalized A system."""
import hashlib
import json
import time
import numpy as np
from native_model import generate, eval_base
from verify import ROOT, PRIME, poly


def inverse(q, h):
    g, u, _ = q.xgcd(h)
    assert g == 1
    return u % h


def jacobian_det(columns, h):
    # A division-free determinant works even in a disconnected reduced algebra.
    state = {0:poly([1])}
    for i in range(len(columns)):
        next_state = {}
        for mask, c in state.items():
            for j, col in enumerate(columns):
                if (mask >> j) & 1:
                    continue
                key = mask | (1 << j)
                sign = 1-2*((mask >> (j+1)).bit_count() % 2)
                next_state[key] = next_state.get(key, poly([])) + sign*(c*col[i] % h)
        state = {k:v % h for k,v in next_state.items()}
    return state[(1 << len(columns))-1]


def main():
    start = time.monotonic()
    spec = json.loads((ROOT/"specification.json").read_text(encoding="utf-8"))
    path = ROOT/"native-points.u16"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == spec["native_sha256"]
    data = np.fromfile(path, dtype="<u2").reshape(-1, 529)
    records = np.fromfile(ROOT/"coefficient-samples.u16", dtype="<u2").reshape(-1,265)
    assert len(data) == 1535 and np.array_equal(data[:,0],records[:,0])
    S, R = spec["S"], spec["R"]
    ops, slots = generate(S,R)
    c5 = poly([0,1])
    total = 0
    for record, source in zip(records,data):
        b = int(source[0])
        h, c6, K, V = map(poly,source[1:].reshape(4,132))
        h += c5**132
        assert h.gcd(h.derivative()) == 1
        ki = inverse(K,h)
        y = poly([0,b,2,0,1])
        D = poly(S)//y
        Z = poly(S)//(y*y)
        d10,d9,d7 = (int(D[j]) for j in (10,9,7))
        c3=(d7-c6*d9-c5*d10+2*c6*c5)%h
        delta=(c3+2*d10*d9-3*c6*d9-3*c5*d10+4*c6*c5)%h
        d=(c3-2*c5-b*c6+4*b)%h
        for q in (c6-int(Z[6]),V,delta,d):
            assert q.gcd(h)==1
        variables = [poly([2]),poly([b]),c6,c5,K,V,poly([]),poly([])]
        def solve_affine(slot, idx):
            v=eval_base(ops,[slot],variables,h)[0]
            slope=eval_base(ops,[slot],variables,h,idx)[0]
            variables[idx]=(-v*inverse(slope,h))%h
        solve_affine(slots[0],6)
        solve_affine(slots[2],7)
        outputs=eval_base(ops,slots,variables,h)
        assert not any(outputs[:6]) and outputs[8]==K**4%h
        r5=outputs[6]*ki**4%h
        columns=[eval_base(ops,slots[:6],variables,h,i) for i in range(2,8)]
        assert jacobian_det(columns,h).gcd(h)==1

        F=poly([*record[1:133],1]);G=poly(record[133:])
        assert F.gcd(F.derivative())==1 and not F.compose_mod(r5,h)
        assert G.compose_mod(r5,h) == F.derivative().compose_mod(r5,h)*K%h
        # Check all characteristic coefficients by Newton sums, so r5
        # generates this algebra (including when h itself is reducible).
        dual=(h.derivative().reverse(131)*h.reverse().inverse_series_trunc(132)).truncate(132)
        tracevec=np.zeros(132,dtype=np.int64)
        tracevec[:len(dual)]=list(map(int,dual))
        powers=poly([1]);moments=[]
        for _ in range(132):
            powers=powers*r5%h
            moments.append(int(tracevec[:len(powers)] @ np.asarray(list(map(int,powers)),dtype=np.int64)) % PRIME)
        reverse=F.reverse(132)
        assert not (reverse.derivative()+reverse*poly(moments)).truncate(132)
        total += 132
    print(f"Native replay: {len(data)} distinct parameter values, {total} simple geometric points.")
    print(f"All six residuals, Jacobian units, characteristic polynomials and K-direction numerators verified in {time.monotonic()-start:.2f} seconds.")


if __name__=="__main__":
    main()
