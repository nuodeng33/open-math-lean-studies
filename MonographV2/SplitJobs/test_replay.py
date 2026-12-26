"""Test source reconstruction and rejection of damaged partitions."""
import replay as s

M = "NW193.Block0008"


def run(repo):
    j, plan, case, files = s.load(repo, "193")
    src = files[M]
    h, rows, footer = s.pairs(M, src)
    assert len(rows) == 115 and list(s.expand(M, src, [115])) == [(M,src)]
    parts = list(s.expand(M, src, [1,56,115]))
    assert parts[-1][0] == M and len(parts) == 3
    for i, (name, sub) in enumerate(parts):
        expected = parts[i-1][0] if i else plan["sources"][M]["imports"][0]
        assert j.IMPORT.findall(sub.decode()) == [expected]
    assert b"".join(b"".join(s.pairs(M,buf)[1]) for _,buf in parts) == b"".join(rows)
    checks = 0

    def reject(fn):
        nonlocal checks
        try:
            fn()
        except (ValueError, KeyError):
            checks += 1
            return
        raise AssertionError("unexpected acceptance")

    for cuts in [[1,3,6], [56,56,115], [], [0,115], [115,115], [116], [True,115], [1,-1,115]]:
        reject(lambda: list(s.expand(M,src,cuts)))
    for bad in [src.replace(b"def ", b"example ",1), src.replace(b"lemma ", b"def ",1),
                src.replace(b"public import", b"import",1), b"".join(h)+b"".join(rows)]:
        reject(lambda: list(s.expand(M,bad,[115])))
    reject(lambda: list(s.records(j,files,{"NW193.NotInPlan":[1]})))
    reject(lambda: list(s.records(j,{M:src},{M:[115]})))
    reject(lambda: list(s.expand(case["endpoint_module"],src,[115])))
    reject(lambda: j.check_kernel("replaying "+M+"\n", [m for m,b in parts]))
    reject(lambda: j.check_kernel("replaying "+M+"\nreplaying "+M+"\n", [M]))
    reject(lambda: j.read_audit("AUDIT "+M+" 1 0 A\n", [m for m,b in parts], []))
    assert checks == 18
    print("System 193, block 8:",len(rows),"pairs,",checks,"rejection tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("run without optimization")
    run(s.ROOT.parent.parent)
