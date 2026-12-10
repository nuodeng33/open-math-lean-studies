# Clipped projections in bottleneck ReLU reconstruction

This A4 release contains the O48 and O49 manuscript and its self-contained reproduction package. It records AI-assisted research and the scope of the mathematical and computational checks. Human authorship verification, external peer review, and MAIS acceptance remain pending.

## Read and reproduce

- [Manuscript PDF](release/clipped-projections/clipped-projections.pdf) and [LaTeX source](release/clipped-projections/clipped-projections.tex).
- [Reproduction ZIP](release/clipped-projections/clipped-projections-reproduction.zip), [SHA-256 checksums](release/clipped-projections/SHA256SUMS), [MD5 checksums](release/clipped-projections/MD5SUMS), and [replay log](release/clipped-projections/replay.log). The ZIP contains the proof notes, exact-arithmetic scripts, and Lean source. Run the Python checks from the extracted archive root with Python 3.12 and SymPy 1.14.0.

```sh
python verify_static.py
python MAIS-O49/verify_pair.py
```

- [中文导读](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/papers/clipped-projections/READING-GUIDE-zh.md) 给出逐节阅读顺序、可手算的例子和复现入口。
- [Pinned GitHub research source](https://github.com/nuodeng33/open-math-lean-studies/tree/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/release/clipped-projections), [A4 audit ledger](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/A4-AUDIT.md), and [independent computational and mathematical review](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/AUDIT-REFEREE.md).
- Official MAIS discussion threads [O48 #58](https://github.com/Math-for-AI-Safety/MAIS/issues/58) and [O49 #60](https://github.com/Math-for-AI-Safety/MAIS/issues/60), with the [pinned A4 problem statements](https://github.com/Math-for-AI-Safety/MAIS/tree/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4).

## Scope

- **O48.** Every positive alignment budget improves the reconstruction loss. The alignment frontier jumps at perfect alignment for bottleneck width at least two, and at width one for sparsity above $3/7$. The equal-loss full-rank local minima are non-strict and have a shut output. The exact right limit and the possible width-one jump at lower sparsity remain open.
- **O49.** Both proposed calibration costs admit strictly better competitors across the printed parameter range. Balanced opposite-sign pairs attain the global minimum when the feature count is twice the bottleneck width and sparsity is sufficiently high. The recovery comparison is scalar. The general unrestricted optimum and higher-dimensional recovery comparison remain open.
- **Verification.** Lean checks both printed O48 questions. For part (1), it establishes the fully aligned optimum, strict improvement at every positive alignment budget, and threshold zero for every allowed width and sparsity. For part (2), it constructs two equal-loss local minima with alignments 1 and 1/2 using an inactive hidden unit. The manuscript proves the right-jump results and gives stronger full-rank local minima. For O49, Lean checks explicit clipping, scaling and block-loss witnesses. The high-sparsity global optimum and scalar recovery comparison are proved in the manuscript. See the [Lean reproduction guide](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/Formal/README.md) and the replay log.
- **Archive status.** Zenodo has reserved `10.5281/zenodo.25040600` for a private draft. The draft is unpublished.
