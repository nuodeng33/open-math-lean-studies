# 第八章 §2 · 固定折叠高度

`fixed_edge_spacing` 从立方菜单的有限端点及相邻间隙判据，推出整数网格上的最优值极限与经验分布。对照 [CUBIC-TRANSITION.md](../../CUBIC-TRANSITION.md) 的式 (E) 和 (5)，取 \(t\ge1\)、\(0\le\zeta<1\)、\(b=\zeta n^{-1/t}\)。维数 \(n=d(N)\) 最终为正，容量 \(k=k(N)\to\infty\)，并且 \(k/n\to0\)。原稿的正折叠情形和零点检查均在该参数域内。

## 有限判据到实际边值

`EdgeProblem.lean` 从整数网格恢复计数 \(p,q\) 和谱坐标 \(x=p/n,y=q/n\)。左端点调用计数 \(n-q\) 的单侧测试，右端点调用 \(p\) 的单侧测试，内部调用真实间隙测试。`FixedScale.lean` 定义 `fixedProblem d k t ζ`，每条边的代价为 \(k\) 乘该边最大成功误差的 \(t\) 次幂。无正误差见证时沿用有限菜单中零代价的约定。

记 \(G=k(y-x),\,U=ku/n,\,V=kv/n,\,c=kw^t\) 和 \(T_{\zeta,c}(U)=(\zeta+(c/U)^{1/t})^t\)。`fixed_signCost` 给出单项的精确缩放。内部判据的两项变为
\[
(x+U/k)\,T_{\zeta,c}(U)+(1-y+V/k)\,T_{\zeta,c}(V).
\]
`fixed_pair_bound` 证明，只要两个正整数给出的 \(U+V\le G\) 且上式至多为一，边的代价就至少为 \(c>0\)。在端点舍去未用的非负项即可。

### 上界与零权重

`FixedNormalize.lean` 与 `FixedUpper.lean` 先舍去非负的系数修正 \(U/k,V/k\)，再令 \(\rho=x+1-y\)。当 \(\rho>0\) 时，归一化权重为 \(x/\rho, (1-y)/\rho\)，并且
\[
\rho\,T_{\zeta,c}(U)=T_{\rho^{1/t}\zeta,\,\rho c}(U).
\]
`fixed_cost_upper` 因而给出实际边代价的上界 \(G\,H_{t,\rho^{1/t}\zeta}(x/\rho)/\rho\)。左右端点分别用单侧检验和 \(H(0)=H(1)\) 推导相同上界。沿有界缩放间隙序列，\(\rho\to1\)，故即使某个有限间隙曾占满整个区间，该上界也最终适用。由 \(H\) 的联合连续性取极限，无需对整数最优分配取极限。

### 舍入与长间隙

* `FixedRound.lean` 的 `fixed_spare_split` 对 \(0<c<G_0H(x_0)\) 选 \(c/H(x_0)<g<G_0\)，再取正分配 \(U+V=g\)，使极限质量严格小于一。`fixed_round` 在网格 \(\delta=k/n\) 上向下取整，每项损失小于 \(\delta\)，计数最终为正。
* `FixedWitness.lean` 的 `fixed_eventually_above` 证明两项余量经过取整和系数修正后仍然有效。若 \(G\to+\infty\)，对任意 \(c>0\) 取两个相同的目标长度 \(c/(1-\zeta)^t+1\)。舍入后的两个括号最终都至多为一，两个系数和也至多为一，故 `fixed_long_gap_law` 得到代价发散。
* `FixedLaw.lean` 的 `fixed_sequential_law` 给出 \(x\to x_0,\ G\to G_0\) 时的极限 \(G_0H(x_0)\)，包括 \(G_0=0\) 及两端的极限。间距定理的序列接口只要求正长度边。`fixed_edge_assumptions` 把该结果和长间隙定律转成一致阈值条件及有界性控制。
* `fixed_edge_spacing` 断言 `fixedProblem` 的最优值趋于 \(J_t(\zeta)\)。对任意最终合法、代价趋于同一极限的菜单，点数与容量之比趋一，经验分布函数在整条实轴上一致收敛至
  \[
  z\longmapsto\frac{\displaystyle\int_0^{\min(1,\max(0,z))}H(x)\,dx}{J_t(\zeta)}.
  \]
  此处的最优值是 `Spacing.Problem.optimum`。将它写为矩阵问题的 \(k W_k^t\) 还要用有序菜单与有限计数集合的对应，这一步由两种尺度共用的转换模块处理。

## 两个常数极限

`FixedZero.lean` 在 \(\zeta=0\) 取消外幂和内根，用指数一的最优分配得到
\[
H_{t,0}(x)=(\sqrt{x}+\sqrt{1-x})^{-2}.
\]
由联合连续性和共同上界，`fixedJ_continuous` 证明 \(J_t\) 在 \([0,1)\) 上连续，`fixedJ_limit_zero` 给出 \(J_t(\zeta)\to\pi/2-1\)。

`FixedTangent.lean` 在底数为 \(1\) 处使用伯努利切线不等式，得到 \(H_{t,\zeta}(x)/(1-\zeta)^t\le M(x)^{-t-1}\)。`FixedOne.lean` 对严格低于该上界的正目标取一组固定的正分配，在 \(\zeta=1\) 处验证加权目标的导数为正，故从左接近一时最终严格可行。`fixedH_limit_one` 给出闭区间上逐点极限，`fixedJ_limit_one` 与 `fixedJ_asymptotic_one` 由控制收敛得到
\[
\lim_{\zeta\uparrow1}\frac{J_t(\zeta)}{(1-\zeta)^t}=I_t,\qquad
\lim_{\zeta\uparrow1}\frac{J_t(\zeta)}{(1-\zeta)^t I_t}=1.
\]
两式只对已定义的积分常数取极限。临界区的 \(k\) 与折叠高度同时变化，需要独立的有限边分析。最优分配和两个 \(I_t\) 特值见 [剖面与积分核对](PROFILES.zh.md)。

## 复核记录

在独立 WSL 目录中解包 `spacing-lean.tar`，其 SHA-256 为 `167ae250aa702fc4bc99a210ed87bd1f5c4bad2237eb7f96c98f71301b264d89`。只共享依赖包，采用 Lean 4.37.1 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，复制有限菜单的 `Bottleneck*`、`EdgeProblem` 与 `Profiles*`。本轮清单由本页和 [PROFILES.zh.md](PROFILES.zh.md) 的表构成。

* `lake build` 合并构建成功。清单中的 27 个源文件与 Windows 专用树逐字节相同，均通过 `--trust=0` 及警告转错误检查。
* 对 151 条公开定理和引理逐名执行 `#print axioms`，核对输出名与清单无重无漏，仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。其中本页的九个固定高度模块有 38 条，`EdgeProblem` 有 4 条，另外 109 条见剖面与积分核对。本轮新增 15 个模块共 57 条。
* `leanchecker` 在各自导入环境中重放 27 个模块的新常量，退出码为零，模块名与清单逐项一致。该项核对覆盖本轮清单，全文其他模块的审计另计。

```bash
export LEAN_NUM_THREADS=2
d=StructureCompetition.CubicTransition
lake build "$d.FixedLaw" "$d.FixedZero" "$d.FixedOne" "$d.IntegralsTwo" "$d.IntegralsExpansion"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in StructureCompetition/CubicTransition/*.lean; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -Dpp.unicode.fun=true "$f"
done
leanchecker --verbose StructureCompetition.CubicTransition
```

以上命令在只含本轮 27 个 `CubicTransition` 模块的树中执行。后续合并其他模块时，通配符和命名空间前缀会相应扩大范围。

| 源文件 | 公开定理及引理 | SHA-256 |
|---|---:|---|
| `EdgeProblem.lean` | 4 | `deaf4348bbd2375c9c25a3c1f2b04a718a954a945878b830c7394ff3df40cf51` |
| `FixedLaw.lean` | 5 | `22f43d2faf44b491377941f5e86f8f74aa6c3c9324b22517ae70254b205ce10a` |
| `FixedNormalize.lean` | 4 | `bca774f13166457ba997096793aff4ae249f622e792e653da4b7424d8b11f799` |
| `FixedOne.lean` | 4 | `833cbeb4f0c0cae21e4ee6e4a5b2dcef787119e24a94125c8eb0215ba2909e5a` |
| `FixedRound.lean` | 4 | `855f8c52658517492fcbacab4aa768882bebacf1923f829068c824539bdf3b50` |
| `FixedScale.lean` | 8 | `0b3ab4a25828847a2a39cce4f781aeae8409e77994b2d9ad684fa228fac910ed` |
| `FixedTangent.lean` | 3 | `44c319181f80d5719db05d654cd81eafb231617093c3e2e2b8ae9fe3532b5bb0` |
| `FixedUpper.lean` | 2 | `3bd2be8a69f992178700353b5859740570390abeb985d7bb624805b05ec45bd4` |
| `FixedWitness.lean` | 3 | `feeec71319bac4668f6211122f4f02ecf4c4ca5a05e8d4fe799e78dd4e7bd069` |
| `FixedZero.lean` | 5 | `027550b44f2903065955d58145a88a231f38915cdd3c48ab964c633ede7be11a` |
