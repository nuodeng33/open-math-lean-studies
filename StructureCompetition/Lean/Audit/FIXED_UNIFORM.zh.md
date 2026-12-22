# 第八章 §2 增补 · 任意试探高度与一致边值

本页接续 [式 (5) 的剖面证明](PROFILES.zh.md) 和 [固定折叠高度的有限判据](FIXED_HEIGHT.zh.md)。两份增补模块均在 `StructureCompetition.CubicTransition` 下，前两页的批次与计数保持原状。

## 开分配区间上的最小值

`FixedMinimum.lean` 定义 \(m(h)\) 为原稿式 (5) 左侧加权和在 \(0<s<1\) 上的下确界。令 \(F\) 代表该加权和，参数范围为 \(t\ge1,\ \zeta\ge0,\ 0<x<1,\ h\ge0\)。

* `fixed_trial_bounds` 从 \(F\le B\) 推出 \(h\le B,\ xh\le sB,\ (1-x)h\le(1-s)B\)。若极限高度为正且位置仍在内点，目标有界的分配序列就有一个内点聚点。`fixed_trial_limit` 允许 \(\zeta,x,h,B\) 同时变化。`fixedObjective_walls` 分别处理 \(s\to0\) 和 \(s\to1\) 的局部发散。
* `fixedMinimum_isLeast` 证明每个非负高度都有实际最小值。`fixedMinimum_base`、`fixedMinimum_strict`、`fixedMinimum_continuous`、`fixedMinimum_atTop` 给出 \(m(0)=\zeta^t\)、严格递增、连续以及无穷远发散。`tendsto_fixedMinimum` 还给出位置、折叠参数和高度共同变化时的极限。对 \(\zeta<1\)，`fixedMinimum_eq_one_iff` 证明 \(m(h)=1\) 当且仅当 \(h=H(x)\)。

## 有界缩放间隙的一致误差

`FixedUniform.lean` 的 `edge_limit_uniform` 对任意满足细网格条件与序列极限定律的间距问题成立，要求极限函数在 \([0,+\infty)\times[0,1]\) 上连续。用有界长度和位置的紧性选取子列，边内任意采样点都趋向同一极限位置，从而在正长度边上得到统一的数值误差界。

`fixed_cost_degenerate` 另证两端与菜单点重合时的实际代价为零。`fixed_uniform_edge_law` 的结论覆盖所有合法边。对任意固定上界 \(B\) 和 \(\varepsilon>0\)，当序号充分大时，若 \(G=k(y-x)\le B\)，则对该边每个 \(z\in[x,y]\) 都有
\[
\big|k\,w_{\rm edge}^t-G\,H(z)\big|<\varepsilon.
\]
这里沿用 \(k\to\infty,\ k/n\to0\)、维数最终为正和 \(0\le\zeta<1\) 的条件。

## 独立核对

沿用 [固定高度核对的私有构建环境](FIXED_HEIGHT.zh.md#复核记录)。两模块共 15 条公开定理与引理。分别通过逐源 `--trust=0` 和警告转错误检查，`#print axioms` 仅列标准三项。在各自导入环境中重放两个模块均成功。专用树与验证源码逐字节一致。

| 源文件 | 公开定理及引理 | SHA-256 |
|---|---:|---|
| `FixedMinimum.lean` | 12 | `e935e8d6c7af3bc72e4a1720803fec7befd10168942e531fa1e9c889c1d12040` |
| `FixedUniform.lean` | 3 | `152ca27a46aa3d9486112e4c80124392fb9d3968419dcc8bc7b93fccfc821bae` |

```bash
export LEAN_NUM_THREADS=2
d=StructureCompetition.CubicTransition
lake build "$d.FixedMinimum" "$d.FixedUniform"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in FixedMinimum FixedUniform; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.unicode.fun=true "StructureCompetition/CubicTransition/$f.lean"
done
leanchecker --verbose "$d.FixedMinimum" "$d.FixedUniform"
```
