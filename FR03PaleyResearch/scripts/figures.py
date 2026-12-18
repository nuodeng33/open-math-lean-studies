import gzip, json, os, numpy as np, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt

def load_json(path):
    # subgroups.json is committed gzipped (~19 MB uncompressed).
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    with gzip.open(path + ".gz", "rt") as f:
        return json.load(f)

R3 = load_json("../data/search3.json"); R1 = load_json("../data/search_main.json")
SG = np.array(load_json("../data/subgroups.json"))
fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
for spec, mk in [("c2.0", "o-"), ("a0.6", "s-")]:
    rr = sorted([r for r in R3 if r["spec"] == spec], key=lambda r: r["p"])
    ax[0].loglog([r["p"] for r in rr], [r["rho"] for r in rr], mk, label="adversarial search, k=" + ("2 sqrt p" if spec == "c2.0" else "p^0.6"))
rr = sorted([r for r in R1 if r["expo"] == 0.6], key=lambda r: r["p"])
ax[0].loglog([r["p"] for r in rr], [r["interval"] for r in rr], "^--", label="interval, k=p^0.6")
ax[0].loglog([r["p"] for r in rr], [r["random_max"] for r in rr], "v--", label="random (max of 10), k=p^0.6")
ps = np.array(sorted(set(r["p"] for r in R3)))
ax[0].loglog(ps, 2 * (2 * np.sqrt(ps)) ** 0.5 / np.sqrt(ps), ":", label="2 sqrt(k)/sqrt(p), k=2 sqrt p")
ax[0].axhline(1, color="k", lw=0.8)
ax[0].set_xlabel("p"); ax[0].set_ylabel("rho = lambda_max(A_S)/sqrt(p)"); ax[0].legend(fontsize=7)
ax[0].set_title("Best rho found (lower bounds on rho_K; evidence only)")
p, d, a, rho = SG[:, 0], SG[:, 1], SG[:, 2], SG[:, 3]
for lo, hi, col in [(13, 1e3, "C0"), (1e3, 1e4, "C1"), (1e4, 1e5, "C2"), (1e5, 4e5, "C3")]:
    m = (p >= lo) & (p < hi)
    bins = np.linspace(0.4, 0.8, 17); xs = []; ys = []
    for i in range(len(bins) - 1):
        mm = m & (a >= bins[i]) & (a < bins[i + 1])
        if mm.any(): xs.append((bins[i] + bins[i + 1]) / 2); ys.append(rho[mm].max())
    ax[1].plot(xs, ys, "o-", color=col, label="p in [%g,%g)" % (lo, hi))
ax[1].set_xlabel("log_p |H|"); ax[1].set_ylabel("max |eig(A_H)|/sqrt p over subgroups"); ax[1].legend(fontsize=8)
ax[1].set_title("Multiplicative subgroups/cosets (exact spectra)")
plt.tight_layout(); plt.savefig("../figures/rho_vs_p.png", dpi=130)
print("saved")
