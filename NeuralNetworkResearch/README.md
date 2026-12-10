# Neural network mathematics

Minrui Xu · [ORCID](https://orcid.org/0009-0004-9123-7093) · [Paper index and citations](papers/README.md) · [Main research overview](../README.md)

Public preprints, submitted candidate solutions, and ongoing proof work are distinguished below. Formal checks are reported at the level of the declarations actually verified; MAIS editorial review is pending.

- [A4 · Clipped projections in bottleneck ReLU reconstruction](#a4--clipped-projections-in-bottleneck-relu-reconstruction)
- [A5 · Group multiplication, weight decay, and representation selection](#a5--group-multiplication-weight-decay-and-representation-selection)
- [O5 · Limiting representation-selection law](#o5--limiting-representation-selection-law)
- [O45 · Antipodal dictionary recovery](#o45--antipodal-dictionary-recovery-and-interference-penalty-transfer)
- [O51 · Regularized phase diagram](#o51--the-regularized-phase-diagram-of-the-two-feature-relu-model)
- [O4 · Ongoing frontier research](#o4--interferenceperformance-frontier-ongoing)


## A4 · Clipped projections in bottleneck ReLU reconstruction

This A4 release contains the O48 and O49 manuscript and its self-contained reproduction package. It records AI-assisted research and the scope of the mathematical and computational checks. Human authorship verification, external peer review, and MAIS acceptance remain pending.

### Read and reproduce

- [Manuscript PDF](release/clipped-projections/clipped-projections.pdf) and [LaTeX source](release/clipped-projections/clipped-projections.tex).
- [Reproduction ZIP](release/clipped-projections/clipped-projections-reproduction.zip), [SHA-256 checksums](release/clipped-projections/SHA256SUMS), [MD5 checksums](release/clipped-projections/MD5SUMS), and [replay log](release/clipped-projections/replay.log). The ZIP contains the proof notes, exact-arithmetic scripts, and Lean source. Run the Python checks from the extracted archive root with Python 3.12 and SymPy 1.14.0.

```sh
python verify_static.py
python MAIS-O49/verify_pair.py
```

- [中文导读](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/papers/clipped-projections/READING-GUIDE-zh.md) 给出逐节阅读顺序、可手算的例子和复现入口。
- [Pinned GitHub research source](https://github.com/nuodeng33/open-math-lean-studies/tree/88c59959713679c6d1cbd32056220ac79f087645/NeuralNetworkResearch/release/clipped-projections), [A4 audit ledger](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/A4-AUDIT.md), and [independent computational and mathematical review](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/AUDIT-REFEREE.md).
- Official MAIS discussion threads [O48 #58](https://github.com/Math-for-AI-Safety/MAIS/issues/58) and [O49 #60](https://github.com/Math-for-AI-Safety/MAIS/issues/60), with the [pinned A4 problem statements](https://github.com/Math-for-AI-Safety/MAIS/tree/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4).

### Scope

- **O48.** Every positive alignment budget improves the reconstruction loss. The alignment frontier jumps at perfect alignment for bottleneck width at least two, and at width one for sparsity above $3/7$. The equal-loss full-rank local minima are non-strict and have a shut output. The exact right limit and the possible width-one jump at lower sparsity remain open.
- **O49.** Both proposed calibration costs admit strictly better competitors across the printed parameter range. Balanced opposite-sign pairs attain the global minimum when the feature count is twice the bottleneck width and sparsity is sufficiently high. The recovery comparison is scalar. The general unrestricted optimum and higher-dimensional recovery comparison remain open.
- **Verification.** Lean checks both printed O48 questions. For part (1), it establishes the fully aligned optimum, strict improvement at every positive alignment budget, and threshold zero for every allowed width and sparsity. For part (2), it constructs two equal-loss local minima with alignments 1 and 1/2 using an inactive hidden unit. The manuscript proves the right-jump results and gives stronger full-rank local minima. For O49, Lean checks explicit clipping, scaling and block-loss witnesses. The high-sparsity global optimum and scalar recovery comparison are proved in the manuscript. See the [Lean reproduction guide](https://github.com/nuodeng33/open-math-lean-studies/blob/76e9ae2b4456cfa75ec6383a2bf63f720842acae/NeuralNetworkResearch/Formal/README.md) and the replay log.
- **Publication.** Cite the [Zenodo v1 preprint](https://doi.org/10.5281/zenodo.25040600). [All versions](https://doi.org/10.5281/zenodo.25040599).

## A5 · Group multiplication, weight decay, and representation selection

- [Manuscript PDF](release/group-decay/group-decay.pdf), [LaTeX source](release/group-decay/group-decay.tex), and [reproduction ZIP](release/group-decay/group-decay-reproduction.zip).
- [SHA-256 checksums](release/group-decay/SHA256SUMS), [MD5 checksums](release/group-decay/MD5SUMS), and [replay log](release/group-decay/replay.log).
- [中文导读](https://github.com/nuodeng33/open-math-lean-studies/blob/5d3d3c823bbab8ecb3da880c4875babfde8ba416/NeuralNetworkResearch/papers/group-decay/READING-GUIDE.zh-CN.md)、[逐项核验范围](https://github.com/nuodeng33/open-math-lean-studies/blob/5d3d3c823bbab8ecb3da880c4875babfde8ba416/NeuralNetworkResearch/papers/group-decay/SCOPE.md)、[独立论证审查](https://github.com/nuodeng33/open-math-lean-studies/blob/5d3d3c823bbab8ecb3da880c4875babfde8ba416/NeuralNetworkResearch/MAIS-O57/TASK-SELECTION-REVIEW.md)与[固定版本发布文件](https://github.com/nuodeng33/open-math-lean-studies/tree/88c59959713679c6d1cbd32056220ac79f087645/NeuralNetworkResearch/release/group-decay)。
- **O57.** At the same subcritical decay, two open sets of positive Gaussian initialization probability converge to networks with a positive gate somewhere for every neuron and select different representation sets on the symmetric group $S_5$. Both width-128 outcomes eventually predict every product correctly. The complete selection law remains open. [MAIS O57 discussion #67](https://github.com/Math-for-AI-Safety/MAIS/issues/67).
- **Verification.** Lean checks the width-128 networks, exact scores and all-input classification margins, the common-decay balance, and the static decay threshold and minimizer results. The manuscript and the accompanying proof establish attraction for complete Clarke trajectories, the spectral key sets, and the positive probability bounds. [Attraction proof](https://github.com/nuodeng33/open-math-lean-studies/blob/5d3d3c823bbab8ecb3da880c4875babfde8ba416/NeuralNetworkResearch/MAIS-O57/LIVE-REPLICATION.md).
- **O52.** The width-independent collapse threshold is identified by a finite variational formula. The requested normalized relative count on growing prime cyclic groups remains open. [Pinned O52 statement](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O52.md).
- **Publication.** Cite the [Zenodo v1 preprint](https://doi.org/10.5281/zenodo.25040669). [All versions](https://doi.org/10.5281/zenodo.25040668). MAIS review remains pending.

## O5 · Limiting representation-selection law

- [Zenodo v1](https://doi.org/10.5281/zenodo.25053990) · [All versions](https://doi.org/10.5281/zenodo.25053989) · [MAIS O5 discussion](https://github.com/Math-for-AI-Safety/MAIS/issues/41#issuecomment-7588666011).
- [PDF](release/o5-selection-law/o5-selection-law.pdf), [LaTeX source](release/o5-selection-law/o5-selection-law.tex), [reproduction ZIP](release/o5-selection-law/o5-selection-law-reproduction.zip), [SHA-256](release/o5-selection-law/SHA256SUMS), and [中文导读](release/o5-selection-law/READING-GUIDE.zh-CN.md).
- The classical proof gives existence for both activations at generic thresholds, non-determinism for nontrivial groups at sufficiently small thresholds, and an exact nonabelian finite-cutoff example. The [pinned research snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/3a4ce09acae2f98884dff7d4fa407751348d39b0/NeuralNetworkResearch/MAIS-O5) includes the independent AI audit and links to the component Lean checks.

## O45 · Antipodal dictionary recovery and interference-penalty transfer

- [Pinned manuscript PDF](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O45/MAIS-O45.pdf) · [LaTeX](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O45/MAIS-O45.tex) · [MAIS #62 submission](https://github.com/Math-for-AI-Safety/MAIS/issues/62#issuecomment-7594020159).
- The candidate solution constructs a full-domain recovery test for each finite dictionary width via adjacent-sector integrals and Hall matching, and gives an explicit overcomplete transfer witness.
- [Lean source](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISO45.lean) · [Reproduction and verification scope](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/O45-O51-REPRODUCTION.md). Population integration, real elimination and the remaining training arguments are classical; the full connected-cell enumeration is not a completed computational run.

## O51 · The regularized phase diagram of the two-feature ReLU model

- [Pinned manuscript PDF](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O51/MAIS-O51.pdf) · [LaTeX](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O51/MAIS-O51.tex) · [MAIS #65 submission](https://github.com/Math-for-AI-Safety/MAIS/issues/65#issuecomment-7594021318) · [Certified phase slice](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/MAIS-O51/certified-phase-slice.pdf).
- The candidate solution specifies phase membership, task losses, coexistence and the critical penalty by finite algebraic-root comparisons. Unequal-magnitude mixed storage is possible, including at equal importance.
- [Lean source](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISO51Global.lean) · [Reproduction and verification scope](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/O45-O51-REPRODUCTION.md). Scale reduction and conditional comparison are checked in Lean; global sign selection, stationary-value completeness and the threshold limit remain classical. No full connected-cell enumeration is claimed.

## O4 · Interference–performance frontier (ongoing)

[Public thread #63](https://github.com/Math-for-AI-Safety/MAIS/issues/63) · [A4 research ledger](https://github.com/nuodeng33/open-math-lean-studies/blob/research/mais-neural-network-math/NeuralNetworkResearch/A4-AUDIT.md).

Exact high-sparsity three- and five-feature planar frontiers and the fixed-sparsity endpoint-analyticity counterexample are documented in the research branch. The general finite-sparsity frontiers and critical cap remain open.
