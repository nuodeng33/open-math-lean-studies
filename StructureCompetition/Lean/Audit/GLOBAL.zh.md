# P3 增补核对 · 全空间误差与严格极值

这份记录针对盲审后增加的四个模块。先前冻结包的审查结论保持原样。统一导入入口是 `StructureCompetition.MatrixPolynomial.GlobalPresentation`。

## 从原文到 Lean

| 原文 | 对应定理及验收点 |
|---|---|
| §1 严格极值、闭值域 | `isLocalExtr_iff_strictTurningPoint`、`OddPosLeadPoly.mem_extrFinset_iff_strict`、`closure_openRange_eq` 分别核对去心邻域严格不等式、实际分支截断集合及原始开值域像的闭包。 |
| §1 三集合和稳定步数 | `matPoly_loci_strict`、`glaeserIter_matPoly_eq_stableCore` 直接以严格极值表述三集合相等，所有正迭代步已达到稳定核。 |
| §5 真实误差 | `globalMenuErr`、`globalW` 用 \(\mathbb R_{\ge0}\cup\{+\infty\}\) 表示先选非空有限菜单、再取全空间上确界，每个目标内再取该菜单中闭输出距离的最小值。`globalMenuErr_eq_top_iff` 精确识别无上界的点误差，`component_distance_attained` 给出单个真实闭输出上的最近点。 |
| §5 球与全空间 | `globalW_le_iff_all_balls`、`globalW_eq_iSup_balls` 对有限非空策略族证明全空间最优值是所有正半径球最优值的上确界，允许无穷。若不存在全局菜单，给每个允许菜单取一个反例，有限个反例同处一球，排除了随球换菜单的漏洞。 |
| §5 式 (4) | `tauGlobal` 取所有扩大后的原始闭区间覆盖全实线的最小数。`tauGlobal_eventually_ball` 以分离标量见证证明对每个非负容差，足够大区间已给出全线计数。`globalW_le_iff`、`global_native_curves` 对任意正菜单数、任意非负实容差给出原组合数阈值。 |
| 原表示和最小表示 | `globalW_R`、`globalW_M` 的成员由真实分量像生成。`global_presentation_minimality` 对任意拓扑空间上的连续满射比较两种误差，不附加上层分量非空、有限或稠密条件。`global_presentation_isLeast` 用恒等表示同时见证两个最小值，`global_native_curves` 的后两式直接给出两个表示下确界的阈值。 |

## 边界

* `globalW_eq_zero_iff` 在零容差恢复全域精确计数。`globalW_eq_top_iff` 对 \(j\ge1\) 证明原表示的最优误差是 \(+\infty\) 当且仅当 \(\tau>1\) 且 \(j\le n\)。有限扩张不能让任一真区间变成全实线，但足够扩张后最左、最右两支能共同覆盖。
* 空的菜单选择域在扩展非负实值中取下确界 \(+\infty\)。比较下界允许任意宇宙的上层空间。将所有表示的误差收为一个集合时，定义中取与数据同宇宙的上层空间，足以包括恒等表示和原文半代数表示。上述比较没有声称所有表示的实际误差相同。
* 这些证明处理全空间容差及 §1 两处语义对应。有限候选容差、三次模型的专门阈值和全映射适当性不在这四个模块中。

## 复核输入与结果

在 WSL Ubuntu 的 `/home/nuodeng/mf25-4371/globalverify.HMDirtM4` 空目录解包 `p3coeff-lean.tar`，原包 SHA-256 为 `8c88e3408884ac7485d597bbfcb95e32d302aa86643cf7393a8011e0e5442384`。从专用树复制以下四个源文件，仅链接已有依赖包目录。用 Lean 4.37.1 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 核验。

| 源文件 | SHA-256 |
|---|---|
| GlobalStrict.lean | `3f6de597437a86818bf9aef23af53545489dfa099f60a77bf1812fcc54e04b72` |
| GlobalMenu.lean | `b2e495c99462c99f29599d2702ace4c3069ea5b6814e98bfcc736eb8266d4d22` |
| GlobalLine.lean | `433109d4a19e068234a4800e1b865b0c6e6f9f82f071210b6dd8ffa95b3dc90a` |
| GlobalPresentation.lean | `8e7ef5f43da702061c0d6ed1e4146dab931209a135c2e960ca2c421d7b3b83ce` |

```bash
export LEAN_NUM_THREADS=2
lake build StructureCompetition.MatrixPolynomial.GlobalPresentation
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in StructureCompetition/MatrixPolynomial/Global*.lean; do
  lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true "$f"
done
leanchecker --verbose StructureCompetition
```

入口重建通过，四个新增源码逐一通过。27 个本地模块源码与专用树相应文件逐字节一致，重放成功且名称清单一致。按各自导入环境重放，未从空环境重放外部依赖。对四模块的 27 条公开定理或引理逐名运行 `#print axioms`，并遍历本地 27 模块全部 1300 条声明调用 `Lean.collectAxioms`。新增模块共 52 条声明，含生成项。两种检查均只见 `propext`、`Classical.choice`、`Quot.sound`。本记录不代表对其他章节的重建或再次盲审。
