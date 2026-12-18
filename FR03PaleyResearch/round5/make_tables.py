import json, collections, statistics as st
seen={}; 
for l in open("cross_trend.jsonl"):
    r=json.loads(l); seen[(r["p"],r["alpha"],r["d"],r["a"])]=r
rows=list(seen.values())
G=collections.defaultdict(list)
for r in rows: G[(r["p"],r["alpha"])].append(r)
print("| p | α | L | random d (#runs): median ρ_× | random d: max ρ_× (H(d) range) | 2√(L/p) | d=1 (common step) | d=−1 | d=2 | d=1/2 |")
print("|---|---|---|---|---|---|---|---|---|---|")
for (p,al),rs in sorted(G.items(), key=lambda t:(t[0][0] in (87481,515761), t[0][0], t[0][1])):
    rnd=[r for r in rs if r["tag"]=="rand"]
    if not rnd: continue
    med=st.median(r["rho"] for r in rnd); mx=max(rnd,key=lambda r:r["rho"])
    Hs=[r["H"] for r in rnd]
    def nm(t):
        v=[r["rho"] for r in rs if r["tag"]==t]; return f"{max(v):.3f}" if v else "–"
    bias=" (n_p=29)" if p==87481 else (" (n_p=37)" if p==515761 else "")
    print(f"| {p}{bias} | {al} | {rs[0]['L']} | {med:.3f} ({len(rnd)}) | {mx['rho']:.3f} ({min(Hs)}–{max(Hs)}) | {rs[0]['rm']:.3f} | {nm('d=1')} | {nm('d=-1')} | {nm('d=2')} | {nm('d=1/2')} |")
print()
for l in open("cross_scan.jsonl"):
    r=json.loads(l)
    print(f"* Scan p = {r['p']}, L = {r['L']} (α = {r['alpha']}), {r['n']} (d, a) pairs: mean ρ_× = {r['mean']:.3f}, 99% quantile {r['q99']:.3f}, max {r['max']:.3f}; 2√(L/p) = {r['rm']:.3f}. Top values (ρ, d, H(d), a): " + ", ".join(f"({t[0]}, {t[1]}, {t[2]}, {t[3]})" for t in r['top'][:6]))
for l in open("scan2.jsonl"):
    r=json.loads(l)
    b=" ; ".join(f"H∈[{k[1:].replace('-1000000000','–∞').replace('-','–')}]: n={v['n']}, max {v['max']:.3f} (d={v['argd']}), mean {v['mean']:.3f}" for k,v in r.items() if k.startswith("H"))
    sa=" ; ".join(f"d={x['d']} (H={x['H']}): max over all a {x['max_over_a']:.3f}, mean {x['mean']:.3f}" for x in r["sup_a"])
    print(f"* Full scan p = 10009, α = {r['alpha']} (L = {r['L']}), all d (a ∈ {{0, random}} for α=0.6, a=0 for α=0.7), by height: {b}. 2√(L/p) = {r['rm']:.3f}. Sup over **all** a for the highest-height d: {sa}.")
