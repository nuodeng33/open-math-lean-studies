# SYMMETRIC 有效模型独立盲审与复现（1 ≤ m ≤ n）

**结论**　对原稿 §1 定理 1 在本切片的分类、稠密覆盖的策略数和 §2 主要误差公式，未发现改变结论的定义偏差、隐藏假设或量词漏洞。单槽算子范数有一处声明覆盖缺口，附录已独立推导并用 Lean 检查。复现仅覆盖下述工作树快照，不对整个 P2 作结论。

## 先从原稿确定判据

先读取 `084c682f:StructureCompetition/SYMMETRIC.md` 与同版 `INTRINSIC.md`，再核对 Lean 定义、声明和证明。取实对称或复 Hermitian 的 n 阶矩阵，n ≥ 2。有效槽允许零，输入为有序元组，输出为和。按所有输入邻域测试相对于联合闭像的开放性，再取输入空间内点。策略由此集合的连通分支给出。必须区分有序分支和不同闭像，也必须区分每个菜单的最坏误差与优化后的菜单误差。

## 逐项核对

| 原稿要求 | 核查结果 |
|---|---|
| 输入、拓扑和成本 | `HermMat` 是实子模，`RankOneAtom` 用实际矩阵秩 ≤ 1 的子类型，`effMap` 对 `Fin m` 求和。子空间与有限乘积保留通常拓扑。没有把符号或零槽方向写入输入。`range_effMap_eq_rankLocus`、`closure_range_effMap` 和 `least_budget` 给出实际像、闭像和最小成本，零矩阵可取空元组。 |
| 相对开放与独立性 | `IsOpenAtInTarget` 量化每个邻域，用 `nhdsWithin` 和整个像的闭包。`robustLocus` 取内点。对 2 ≤ m ≤ n，`robust_iff_full_rank` 与 `robust_iff_independent` 给出两个双向等价。`atomDir` 在零处为零，非零处由带符号外积还原，不假设方向可连续选择。`local_section` 在基点连续，局部覆盖所有秩 ≤ m 的目标，已足以推出所需开放性。 |
| 单槽顶点与两种符号 | `effMap_one`、`robustLocus_one`、`one_component`、`one_component_output` 覆盖顶点，证明分支类型非空且至多一个，像为整个秩 ≤ 1 锥。`one_component_errors` 对任一实际分支用 `Unit` 重编号，两项 Schatten 误差的 t 次方都为 1 − 1/n。 |
| 有序分支和闭像 | `componentSet` 由实际 `ConnectedComponents` 定义。`word_constant` 与 `wordFiber_pathConnected` 双向排除不同符号字合并、同字再分裂，包括实方阵情形。`component_classification` 给出等价及每个分支的集合等式，`component_count` 得 2^m。`wordFiber_image` 给出精确惯性层，取闭包才得到 i₊ ≤ p、i₋ ≤ m − p。`output_signature` 满射到 `Fin (m+1)`，`private_signature` 对每个 p 给出只有该计数可覆盖的点，包括 p = 0,m。其余有限个闭集之并的补集给出相对开邻域。 |
| 稠密覆盖 | `dense_refinement_lower_bound` 对任意指标类型、每个成员包含在某一分支闭包内、所有像的并稠密于联合闭像的族，给出从 `Fin (m+1)` 到指标类型的嵌入。没有假设指标有限或预先有 m+1 个成员。证明只对有限种计数取闭并。`dense_component_upper_bound` 用实际分支达到该界，特化 m = n 即 n+1。不可缺少的是不同计数，重复同一计数的有序分支可以删减。 |
| 测试集与误差 | `Basic` 对非空有限菜单先逐点取最小，再对测试集取上确界，最后对大小 ≤ j 的菜单取下确界。自适应误差用联合闭像。`WithNorm` 同时改变距离与单位球。`component_errors` 对任意实范数及每个 j ≥ 1 将实际分支族和计数族对应，并另证自适应误差相等。 |
| 范数结论 | `schatten_infDist_sigLocus_rpow` 分别累加两侧被舍去的谱质量。`component_schatten` 对任意实 t ≥ 1、2 ≤ m ≤ n 给出自适应与固定误差的 t 次方分别为 1 − m/n 和 1 − ⌊m/2⌋/n。`component_opNorm` 覆盖 2 ≤ m < n。`component_omission` 在 m = n 量化每个非空分支菜单和遗漏的闭像，最坏误差恰为 1。`component_every_norm_gap` 对任意实范数给出自适应误差为零、固定误差严格为正。 |

## 边界与风险

- `opNorm_m_lt_n` 可取 m = 1，但其索引族是两个符号闭像。单槽实际只有一个分支。此时仅可直接沿用联合闭像的误差，再由唯一分支推出固定误差。附录对实际 `outputs` 完成此检查。快照的库中没有这条单槽算子范数专门声明。尤其不能把 `schatten_W_one_rpow` 的计数族公式用于单槽有效模型。
- 输入空间可缩、私有点周围的相对开邻域、m = n 的唯一典型成本等原稿附带叙述，未在本次核查的九个模块中找到逐项对应的专门声明。例如 `isConnected_effInput` 本身只声称连通。这里不把这些叙述计作逐条形式化。
- 未审 m > n、原始网络、射影线提升、最大开放限制或一般半代数系统。使用 `RawAndQuotient` 中的等价证明核对有效槽独立性，不延伸到其他模型的结论。

## 复现记录

在 Ubuntu WSL 新建 `~/mf25-4371/blind-effective.3dlsowEh`，复制工作树源码及工程配置，项目未携带任何构建产物。只链接已有依赖目录。Lean 4.37.1，mathlib 检出版本 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 与锁定版本相同。没有从头构建或独立重放全部第三方依赖。

工作树基于 `a8f6e761d6c1369fffe340b3f3d6fbd7154bc6d8`，含未提交文件。快照的入口导入 `ComponentErrors`。下列命令在 `StructureCompetition/Lean` 目录执行，最后一项为本次 17 个实际构建的项目源文件及 3 个工程文件的联合摘要，按原始字节计算。

```bash
set -e
d=$(mktemp -d ~/mf25-4371/blind-effective.XXXXXXXX)
cp -r StructureCompetition StructureCompetition.lean lake-manifest.json lakefile.toml lean-toolchain "$d"
mkdir "$d"/{Audit,.lake}
cp Audit/AxiomsSymmetric.lean "$d"/Audit/
cd "$d"
ln -s ~/mf25-4371/Lean/.lake/packages .lake/packages
export LEAN_NUM_THREADS=3
lake build Audit.AxiomsSymmetric >build.log 2>&1
lake env leanchecker -v StructureCompetition.Symmetric >replay.log 2>&1
{ awk '/ Built StructureCompetition| Built Audit/ {gsub(/[.]/,"/",$4); print $4 ".lean"}' build.log
  printf '%s\n' lake-manifest.json lakefile.toml lean-toolchain
} | LC_ALL=C sort | xargs sha256sum | sha256sum
```

- 联合 SHA-256 为 `6f90d00147a6e59f9ca72a7521d9e6a777f8159bd96d76263c645caa568b9d69`。核对时这 20 个文件与工作树逐字节相同。
- 构建退出码 0，Lake 报告 5615 个任务。重放退出码 0，日志列出入口及 Atoms、Spectral、SchattenNorm、Theorem1、Elimination、RawAndQuotient、SignWords、FramePaths、ComponentErrors 共 10 个模块。
- 对照九个源码文件的公开 lemma 和 theorem 声明，172 条 `#print axioms` 无重复，日志中的名称逐项匹配。合并跨行结果后，172 项均只列出 `propext`、`Classical.choice`、`Quot.sound`。另以实数 n=m=2、t=1 和复数 n=3、m=2、t=3/2 实例检查了 `component_schatten` 的类型。

<details>
<summary>附录　单槽算子范数的独立 Lean 检查</summary>

在上述构建目录用 `lake env lean --stdin` 检查下段。结果只依赖同样三个标准公理。此检查不在上述 172 项内，未修改库源码。

```lean
import StructureCompetition.Symmetric
open StructureCompetition StructureCompetition.HermMat StructureCompetition.RankOneAtom
open scoped Matrix Matrix.Norms.Elementwise
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
theorem effectiveOneOpNormProbe (hn : 1 < n) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (outputs 𝕜 n 1) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (outputs 𝕜 n 1) 1 = 1 := by
  classical
  let N := opNormHerm 𝕜 n
  let C := ConnectedComponents (robustLocus (effMap 𝕜 n 1))
  obtain ⟨c⟩ := (one_component (𝕜 := 𝕜) (n := n)).1
  let _ : Nonempty C := ⟨c⟩
  let S := fun d : C => WithNorm.ofX N '' outputs 𝕜 n 1 d
  let K := Metric.sphere (0 : WithNorm N) 1
  have he (d : C) : S d = WithNorm.ofX N '' rankLocus 𝕜 n 1 := by
    simp only [S, outputs, one_component_output, (isClosed_rankLocus 1).closure_eq]
  have hL : globalClosure S = WithNorm.ofX N '' rankLocus 𝕜 n 1 := by
    simp only [globalClosure, he, Set.iUnion_const, (isClosed_image_ofX_herm N (isClosed_rankLocus 1)).closure_eq]
  have ha : W_inf S K = 1 := by
    have h := (opNorm_m_lt_n (𝕜 := 𝕜) hn).1
    unfold WithNorm.W_inf_norm W_inf at h
    rw [globalClosure_sigFamily_norm] at h
    unfold W_inf
    rw [hL]
    exact h
  refine ⟨ha,?_⟩
  change W S K 1 = 1
  have hm (T : Finset C) (ht : T.Nonempty) : menuErr S K T ht = 1 := by
    have hu : T = {c} := by
      let _ : Subsingleton C := (one_component (𝕜 := 𝕜) (n := n)).2
      obtain ⟨v,hv⟩ := ht
      ext x
      simp [Subsingleton.elim x v,hv,Subsingleton.elim c v]
    subst T
    unfold W_inf at ha
    rw [hL] at ha
    unfold menuErr menuPointErr strategyErr closedAttainable
    simpa only [Finset.inf'_singleton, he,
      (isClosed_image_ofX_herm N (isClosed_rankLocus 1)).closure_eq] using ha
  unfold W
  rw [show { r : ℝ | ∃ (T : Finset C) (hT : T.Nonempty), T.card ≤ 1 ∧ r = menuErr S K T hT } = {1} from ?_, csInf_singleton]
  ext r
  constructor
  · rintro ⟨T,ht,_,rfl⟩
    exact hm T ht
  · intro hr
    exact ⟨{c}, Finset.singleton_nonempty c, by simp, (show r = 1 from hr).trans (hm _ _).symm⟩
#print axioms effectiveOneOpNormProbe
```

</details>
