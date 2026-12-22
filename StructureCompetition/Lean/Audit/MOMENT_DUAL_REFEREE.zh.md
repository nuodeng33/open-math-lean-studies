# 二阶矩比较的对偶部分独立数学审查

原稿为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:StructureCompetition/MOMENT-COMPARISON.md`，SHA-256 为 `9385cbc744d4168cfe00c41f678ea6d81714011524c97bec18949e0ad7941f25`。先核原稿，再提取 `89e5b0bea47593aa04753232b1dab0bf5b33e01d:StructureCompetition/Lean/StructureCompetition/MomentComparison`。截至 `Nuclear` 的八份源码共 898 行。在该目录按文件名排序执行 `sha256sum *.lean | sha256sum`，清单摘要为 `b9967fa6bc114fd41030b5757aa376041ff4e85a25101b61e5f9b1bedefd3510`。本次为第三关，核对数学对象、量词、等号及退化情形，未重做内核重放。

## 结论

原稿 §1 中关于球面误差的精确最大值 (1)、取等矩阵 (2)、算子范数约束、逐点谱界、可行集紧性及全部接触方向的结论成立。§2 所需对称算子的迹配对、拉回、谱分解和核范数有明确实现。八份源码没有把一阶误差的平方与二阶矩的迹混用，也未将整个锥替换成某一条计算历史。

本批尚未处理 §1 开头的二阶矩锥闭性、一般分布表示与有限项数界，也没有处理 §2 的锥保持、映射诱导的核范数、闭包代价和比较定理 (3)–(6)。这些结论不从本次核对自动获得。

## 误差与极值

* `Directions` 的 `Cone` 要求闭集、对所有实数数乘稳定、线性张成为全空间，不假设凸性或加法封闭。`miss` 是对整个集合的 `infDist`，`error` 在真实单位球面取上确界。单位 \(x,u\) 的基本恒等式为
  \[
  \operatorname{dist}(x,tu)^2+\langle x,u\rangle^2
   =1+(t-\langle x,u\rangle)^2 .
  \]
  它同时给出投影上界及 `Near` 的等号含义。利用张成可取内积非零方向，故点误差小于一。闭性与有限维性保证取得最近点，该点非零，归一化即给最近方向。`Near` 允许两个符号，原稿的最大内积方向取其中正号即可。球面紧性给出最坏目标和 \(E_K<1\)。
* `Rayleigh` 与 `DualBound` 用实连续线性算子表示矩阵。`least`、`greatest` 以球面二次型的下确界、上确界定义。取到最小值后，仅对自伴算子使用最小值对应特征向量。`Dual` 要求对称、在 \(K\) 上二次型非负及在全空间上不超过 \(\|x\|^2\)，恰为 \(Q\in P_K,\ Q\preceq I\)。对特征值 \(a\)、一般上界 \(b\ge0\)、最近方向 \(u\)，写 \(u=\langle x,u\rangle x+v\)，得到
  \(0\le a(1-\delta^2)+b\delta^2,\ \delta=\operatorname{dist}(x,K)\)。
  用 \(E_K<1\) 除去正分母，得到 \(\lambda_{\min}\ge-bR_K\)。`pointwise` 再取 \(b=\max(0,\lambda_{\max})\)。
* `Extremal` 验证 \(I-pp^t/(1-E_K^2)\) 在最坏单位向量 \(p\) 处取 \(-R_K\) 并满足全体约束。`dual_max` 给 `IsGreatest`，因而包含达到性。零误差时同一构造仍可行。`dual_op_le` 给 \(\|Q\|_{\rm op}\le\max(R_K,1)\)，`dual_max_unit` 含临界值 \(E_K^2=1/2\)。`scaled_properties` 在没有半阈值时给出范数至多一、在 \(p\) 处取 \(-E_K^2\) 的缩放见证。`TracePair` 的 `dual_compact` 另证约束为闭集且位于有限维闭球内。
* `Contacts` 的 `dual_equality` 对任意给定的最小单位特征向量和它的每个最近方向成立。首先 \(0<b+R_Kb\) 强迫 \(\delta=E_K\)，继而在锥上的下界与正交项上界同时取等，得到 \(u^tQu=0,\ Qv=v\)。此证明也允许正交分量为零。显式极值式和最坏向量使用 `Nontrivial E`，即至少一维。零维的球面为空，源码对误差作零值处理，不声称存在单位向量。

## 二阶矩接口

`TracePair` 的 `Sym E` 是自伴算子线性子空间，`atom x` 为 \(xx^t\)。`observe Q Z` 直接取 \(\operatorname{tr}(QZ)\)，允许首项 \(Q\) 为一般算子。代入 `atom` 恢复 \(\langle Qx,x\rangle\)，单位算子恢复真实的迹。若对称 \(Q\) 的线性泛函为零，则全部二次型为零，极化给 \(Q=0\)。有限维等维性将此单射提升为 `traceEquiv`。因此对独立的两个有限维实内积空间和任意线性映射 \(\Phi\)，`observe_pull` 确有
\(\operatorname{tr}((\mathrm{pull}\,\Phi\,Q)Z)=\operatorname{tr}(Q\Phi(Z))\)。无需两空间同维，也无需假设 \(\Phi\) 对全体半正定矩阵保正。

`Spectral` 从正交特征基展开，对重根不要求单性。`PSD.iff` 把全空间二次型非负转成每个特征值非负，`PSD.lower` 用这些非负权重将全空间下界提升到迹。`Nuclear` 的 `nuclear` 为特征值绝对值之和，对实对称算子即奇异值之和。它在半正定锥上等于迹，秩一原子上的值为 \(\|x\|^2\)。谱分解给 \(|\operatorname{tr}(QZ)|\le\|Q\|_{\rm op}\,\mathrm{nuclear}(Z)\)，用特征值符号构造对称见证，零特征值取正号仍取等。`nuclear_max` 因而给出真正的对偶最大值。源码还证明绝对齐次性、三角不等式、正定性及
\(\|Z\|_{\rm op}\le\mathrm{nuclear}(Z)\le\dim(E)\|Z\|_{\rm op}\)。
`Sym E` 继承的 `‖·‖` 仍是算子范数，核范数使用显式函数。这一区别在后续核对映射代价时需保留。
