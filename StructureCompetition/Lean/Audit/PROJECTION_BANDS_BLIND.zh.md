# 第七章 ProjectionBands 独立复验

检查对象为 `StructureCompetition.ProjectionBands` 的 23 个模块，按 `Family`、`Flags`、`Stretch` 三个公开入口追溯。它们为 `StructureCompetition/INTRINSIC.md` 所用的半代数几何提供局部引理。本文只报告这三组实际结论，完整的标记归纳和文章中 Hardt 型结论需另查上层组合。

## 数学范围

**实根覆盖。** `Uniform` 要求每个成员自身的各条纵纤维具有同一次数和同一非零常数首项，不同成员的次数和首项可以不同。斜向换坐标及恒零成员分流在调用方完成。多项式的每条纤维都有界根区间，上界随其余坐标多项式地变化。对次数归纳后，导数根来自有限个全局连续截面。每条截面与当前闭区间取截断递归分割，保留端点，允许截面相交和区间退化。

两端之间若导数无根，函数平方的极小点唯一。两个不同点有相同函数值会给出导数零点，函数值异号且绝对值相等时则可在两点之间找到零点，矛盾。把移动闭区间拉回固定紧区间，极小点的唯一性保证选择连续，半代数图由极小性量词消去获得。得到的截面族只承诺覆盖全部根，截面在某些纤维上可以不取根。测试 `repeated_graph` 在外部对任意多项式函数 f 取 (t−f(x))²，检验重根图被覆盖。

**重心细分。** `subdivide_complex` 接收归一化且向下面封闭的原复形。非空面作新顶点，正支撑的面构成包含链。重心线性映射将每条链的最大面还原成原点的精确支撑。满射由逐层剥去正坐标的最小值给出。若两条链实现同一点，严格坐标间隙迫使两链合在一起依然可比。对系数不同的面取外侧顶点，单个坐标即可排除差异。外部测试 `unique_support_lift` 合并双射和最大标签结论，逐个原点给出唯一带正确支撑的原像。`flag` 用它把同支撑测试转换成同最大标记测试。零维由 `canMark_zero` 单独给出。

**纵向变换。** `stretch` 需要紧的半代数底面、两组连续有序半代数墙以及逐底点完全一致的墙重合关系。相邻墙之间使用同一闭区间参数配对，不除以区间长度。双向的严格比较与唯一性使相邻片在边界一致。有限片的紧图给出连续性，图的半代数性单独证明。结论的连续性限于闭带，包含单墙和多墙重合情形。外部测试 `every_wall` 从上下两项严格侧别推出每一编号墙都被精确送到对应墙。

## 核验记录

独立 Windows 目录使用 Lean 4.37.1，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。复核使用正式树的源码副本和固定上游，未借用作者的 ProjectionBands 编译对象。八个根覆盖源先为本人的坐标衔接独立编译，余下十五个源在同一私有目录补齐。构建前后逐模块核对 LF 规范化源码和模块集合，并用编译器 `LeanChecker.replayFromImports` 对每个明确模块名作内核重放。

共 180 项声明，其中 63 项具名证明。逐项比较 `collectAxioms` 和 `#print axioms`，仅见 `propext`、`Classical.choice`、`Quot.sound` 的子集。三个独立外部复用证明也已严格编译、逐项打印公理并由 `leanchecker -v` 重放。

| 记录 | SHA-256 |
|---|---|
| 模块名到 LF 源码摘要的排序紧凑 JSON | `23753f1e28e080698eef237b5640285536df6a2d751a9d5e6e6f0947b879a93a` |
| 逐声明记录 | `5996c6f0cffd3303d4f38c0865b97c29f7ffa06134b268664591ebc7ec3417f0` |
| 三项外部复用源码 | `10889652f0e276dec4b849b0158d8a4cb8f582b057bea2d7dbc464033cbd68ed` |
| 外部复用公理输出 | `fc5f91d5be7a4bc64f0fcbb7926f8b314bc117b0b19352966210592842205edc` |
| 外部复用重放日志 | `8ec844704eb38ee4fb926304f995a2593cda4ed6ffecbac4edf0881e8943799e` |

## 外部复用源码

以下作为独立 Lean 文件使用，代码块保留末尾换行。

```lean
module

public import StructureCompetition.ProjectionBands.Family
public import StructureCompetition.ProjectionBands.Flags
public import StructureCompetition.ProjectionBands.Stretch

@[expose] public section
namespace OutsideProjectionBands
open Set Polynomial StructureCompetition StructureCompetition.RealProjection
open StructureCompetition.ProjectionBands StructureCompetition.Triangulation
open StructureCompetition.Intrinsic.Marked
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem repeated_graph {f : E → ℝ} (h : IsPoly f) :
    ∃ S : Finset (Slice E), ∀ x, ∃ r ∈ S, r.val x = f x := by
  let F := fun z : E × ℝ => (z.2-f z.1)^2
  have hf : IsPoly F := (PMap.snd.scalar.sub (h.comp PMap.fst)).pow 2
  have hu : Uniform F := by
    refine ⟨2,1,one_ne_zero,fun x => ⟨(X-C (f x))^2,?_,?_,?_⟩⟩
    · rw [natDegree_pow,natDegree_X_sub_C]
    · exact ((monic_X_sub_C _).pow 2).leadingCoeff
    intro t
    simp [F]
  obtain ⟨S,cov⟩ := cover_one hf hu
  exact ⟨S,fun x => cov x _ (by simp [F])⟩

theorem unique_support_lift {V : Type} [Fintype V] (K : Set (V → ℝ))
    (simplex : ∀ x ∈ K, normalized x)
    (faces : ∀ x ∈ K, ∀ y, normalized y → Intrinsic.Marked.support y ⊆ Intrinsic.Marked.support x → y ∈ K)
    (x : V → ℝ) (hx : x ∈ K) :
    let d := subdivide_complex K simplex faces
    ∃! z, z ∈ d.L ∧ d.g z = x ∧
      ∃ σ : Finset V, IsGreatest (Intrinsic.Marked.support z) σ ∧ Intrinsic.Marked.support x = (σ : Set V) := by
  let d := subdivide_complex K simplex faces
  obtain ⟨z,hz,eq⟩ := d.bijOn.surjOn hx
  obtain ⟨σ,great,supp⟩ := d.greatest z hz
  refine ⟨z,⟨hz,eq,σ,great,eq ▸ supp⟩,?_⟩
  intro y hy
  exact d.bijOn.injOn hy.1 hz (hy.2.1.trans eq.symm)

omit [FiniteDimensional ℝ E] in
theorem every_wall {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}
    (hc : IsCompact K) (hd : Semi (fun x => x ∈ K)) (hu : Walls K u) (hv : Walls K v)
    (he : ∀ x ∈ K, ∀ i j, u i x = u j x ↔ v i x = v j x)
    (x : E) (hx : x ∈ K) (j : Fin (n+1)) :
    (ProjectionBands.stretch hc hd hu hv he).s (x,u j x) = v j x := by
  let H := ProjectionBands.stretch hc hd hu hv he
  have mem : (x,u j x) ∈ region K u :=
    ⟨hx,hu.ordered x hx (Fin.zero_le j),hu.ordered x hx (Fin.le_last j)⟩
  exact le_antisymm
    (le_of_not_gt fun bad => (lt_irrefl _) ((H.above _ mem j).mpr bad))
    (le_of_not_gt fun bad => (lt_irrefl _) ((H.below _ mem j).mpr bad))

end
end OutsideProjectionBands
```
