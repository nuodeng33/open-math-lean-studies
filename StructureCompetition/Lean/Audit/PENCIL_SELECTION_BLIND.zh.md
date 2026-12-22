# 第十章铅笔方向与双读出障碍的独立第四关

本次只审查 [FiniteCover](../StructureCompetition/PencilSelection/FiniteCover.lean) 与 [GenuineGuard](../StructureCompetition/PencilSelection/GenuineGuard.lean) 在冻结时所需的 150 个本包模块。先从研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/` 重建目标，按冻结清单独立编译并重放，再从包外核验量词。主要原文为 `PENCIL-SELECTION.md` 第 1 至 4 节、`ONE-DIRECTION-SHARED.md` 及 `PAIR-OBSTRUCTION.md` 第 1 至 4 节和第 5 节的有理例。复核与作者、第三关相互独立。

**结论**　对固定弱数据的方向修正、两规则结论、受限输出的双读出判据，以及有理例通过复核，适用前提如下。**本批不能验收每个 44 次目标的共同弱解存在性。** 第一个未接通的位置是原稿第 1 节到该目标的正则弱数据。`chart_exists` 从给定弱对给出图表，并不同时给出两个合格实根、无穷端条件或原始标记唯一性。对一般弱解，六门共同空间的极限排除仍有显式前提。具体 `ThreeShared` 实例无需补这一前提。

## 数学语义

1. [Program](../StructureCompetition/PencilSelection/Program.lean) 从 $\langle 1,X\rangle$ 出发，每步可在全部旧读出中取任意两元相乘，再作自由线性组合。`program_degree` 归纳得到六步自动界 64，故使用 65 个系数坐标时能保留全部项。[Prefix](../StructureCompetition/PencilSelection/Prefix.lean) 的 $H$ 为首一、中心化、常数为零的八次式，$L=X^4+dX^2+eX$，$T=HL$。`program_V` 确认真实四乘法前缀。$V^2$ 取乘积张成的子空间。在 $h\ne0$ 下，[Individual](../StructureCompetition/PencilSelection/Individual.lean) 对每个单独成员选择程序，[Simultaneous](../StructureCompetition/PencilSelection/Simultaneous.lean) 为整个平面给出另外三门。下附 `common_prefix` 分开核验两种量词次序。
2. [EndData](../StructureCompetition/PencilSelection/EndData.lean) 的 `GoodRoot` 要求 $p(a)=0$、简单性、行列式、$\alpha$ 和 $j$ 非零。原稿更强的符号条件没有作为隐藏假设。[Finite](../StructureCompetition/PencilSelection/Finite.lean) 以交叉论证选择两个分离的真实位置，若平移恰等于一个根，使用另一根。分离的阈值可随方向变化。[ParallelLimit](../StructureCompetition/PencilSelection/ParallelLimit.lean) 的 `GoodInfinity` 要求 $\det(B',\beta)\ne0$ 及 $\lambda\ne r$，覆盖第一分量为零的方向。[AllDirections](../StructureCompetition/PencilSelection/AllDirections.lean) 恢复 $F+b_0G+v$，其中 $v\in V$。外部 `arbitrary_direction` 展开两个真实首一十二次操作数、任意非零方向、任意分离阈值、$D=\langle LX^2,LX,X^3\rangle$ 中的两误差及其加权和为零。两列的全部次数 $\ge7$ 的系数保留。乘积 $FG$ 本身没有相应恒等式。
3. [Ray](../StructureCompetition/PencilSelection/Ray.lean) 的 `ray_modulo` 保留式 (3) 的负号、$1/2$ 以及 $(a-\tau)^{-3}$。两条极限射线独立还须两个 $j/\alpha$ 不同、平移避开两个根。[BoundedRules](../StructureCompetition/PencilSelection/BoundedRules.lean) 在两个饱和开域上取齐次规则，共用一个界。`Selection.weights` 包含二位置之差的倒数和插值权重，`Selection.data` 包含误差、四个操作数及减去乘积后的旧项。`TwoRules.arcs` 另给有限弧覆盖。[OneRule](../StructureCompetition/PencilSelection/OneRule.lean) 只需第一张仿射图上的两个有界连续位置和相应组合可读，利用不动点与标记唯一性推出矛盾。外部 `two_bounded`、`one_fails` 分别检查存在性和必要性，后者保留唯一性假设。
4. [PairDistance](../StructureCompetition/PencilSelection/PairDistance.lean) 先取同一六门程序中的两个读出，各自实际次数至多 24，然后取闭包距离。`rho24_eq` 等于各程序在该限制下两个距离的最大值的下确界。[SixPair](../StructureCompetition/PencilSelection/SixPair.lean) 用第 24、20 行子式反推出末两乘积的次数界，两次乘积次序和由第五门进入第六门的可能性均保留。普通十二次前缀之外的串联、十六加八、混合串联分别用 $A$、$\chi$、混合行列式排除。混合情形保留十六次寄存器的任意平移系数。没有对趋近程序参数额外假定有界。
5. [BasisRecovery](../StructureCompetition/PencilSelection/BasisRecovery.lean) 使用原稿式 (7a) 的十个坐标恢复约化基，余项最高 16 且第 15 行消失。过程只需除以二。[OrdinaryGuard](../StructureCompetition/PencilSelection/OrdinaryGuard.lean) 的 `PairGuards.closure` 从已中心化的共同逼近恢复全空间极限，无须 $h\ne0$。[PairObstruction](../StructureCompetition/PencilSelection/PairObstruction.lean) 把模 $V$ 独立的两读出还原为弱对加旧项。若全空间不在六门 Grassmann 闭包且四项头部检验通过，即得严格正距离。[PairDichotomy](../StructureCompetition/PencilSelection/PairDichotomy.lean) 在 $h\ne0$ 下补上相关方向的真实可达性。外部 `both_tests` 保留全部四项及全空间前提。
6. [SharedPair](../StructureCompetition/PencilSelection/SharedPair.lean) 以实际塔实例的旗排除证明 `shared_no_grass`，无需外加一般几何假设。外部 `actual_witness` 对该空间任取两元核验二分。作为反向检查，`genuinePrefix` 取 $H=X^8+X^3,L=X^4$，由 $T^2$ 与 $T(T+H+L+X^2+X)$ 得到同一程序中两个读出。`examples` 核对两例混合子式依次为 $-87/512$、$31/32$，都通过头部检验，但前者距离严格正、后者为零。因此头部检验本身无法代替全空间极限排除。
7. 本批也未覆盖对一般目标的个体下界六、原始标记的区间证书，或 `PAIR-OBSTRUCTION.md` 式 (8) 至 (10) 的目标误差比较。一般 `Pencil` 的 `six_zero_iff` 与 `strict_penalty` 给出闭包判据及有前提的严格比较。固定某个弱解的障碍不能排除同一目标的别种弱解。

## 独立复现

两个入口的递归闭包分别为 100、143 个模块，合并去重共 199 个，含 150 个本包、25 个 SharedReadout、20 个 ThreeShared 及 4 个基础模块。空目录中仅放入这些源码与三项配置，核对 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 和全部九个依赖的提交及已跟踪文件状态。单线程按导入次序执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dformat.width=1000000`。禁用构造扫描通过。199 个模块逐个执行 `leanchecker -v`，每个模块的重放记录单独核名，全部 597 个对象文件的重放前后摘要一致。

以 `import all` 遍历常量，对照 `collectAxioms` 与 `#print axioms`，并只从两个公开入口再次打印所有公开具名证明。199 个模块共 3619 条常量、2474 条定理常量、1364 条按源码位置和名称核验的具名证明，其中公开 1348 条。150 个本包模块共 2622 条常量、1700 条定理常量、929 条公开具名证明。本包 2338 条依赖三项标准公理，147 条仅用 `propext`，131 条不依赖公理，4 条用 `propext` 和 `Quot.sound`，2 条用 `propext` 和 `Classical.choice`。上游同样仅用三项许可公理的子集。下附十条外部证明均严格编译、打印三项标准公理并重放，单独计数。

|对象|SHA-256|
|---|---|
|`PENCIL-SELECTION.md`|`9b1dafe2b1484eba456e63821f6aaf1253254a1eee1ca8090fed05e24496bbfc`|
|`ONE-DIRECTION-SHARED.md`|`bcb6ae19a68855cb3c89299cf04eb2df64c9790b009ec2c8b237c6a0ff25f16a`|
|`PAIR-OBSTRUCTION.md`|`1cdde8e0684b1dc0ccdcc68c63e8328d4c4bfd2ba4b3e573cacaa5104633f12d`|
|150 源按项目相对路径排序的 `sha256sum` 行|`323525856fc52b732278277e5a3eb65d87824d7173cbc4d039abaac564e0dd0f`|
|150 模块名映射|`ee6aa15c3417c16ac342f81a534ffb2b055f4385f416df976c7b028d962f0c99`|
|199 源与三项配置的相对路径映射|`ae1334adcc61ee42ed2022efc8a37b8a42829f89814e27c62d46f6edfd86edc6`|
|597 个对象的相对路径映射|`f03fdf3ffca0abbbcd5e16ebc6bdec06e2252761fb1b4d110e631b5d4fa826ac`|
|199 条重放行|`bf8b9432671fb184cb3bfdd8260d81cbb8ab699c6a3cff27ed8b67ef2278e879`|
|全部常量检查器|`447227df7e5051fc8c90b704b629ccd66631f6a909f7e0b4ac355558c3bb8bbe`|
|全部常量检查结果|`ce1ba7171ee2f427d1a1df7bced962e24d7f5dc928ae11f64d8269d1a78f5458`|
|公开具名证明打印文件|`06c01bfc1c41698426e89b092d06621de66c9fe5237481ffa09b851aa61fa793`|
|公开具名证明打印结果|`e00e6add6b5afdf08bf5ebaa3ebbb43fdd3838a561a775fdc85b2c4cefe89af9`|
|逐条记录|`fe91f652c4e12330ccd4654e93c93415066e137162bfe7c105ea948f45ca5450`|
|下附外部证明文件|`9258bed2a71f475b48d8d0b4bfd98af75b2791ae776eca605e0dd0910f19e9cf`|
|外部证明打印结果|`78d89b98a02333694572a0eeec254504deb325d3bce20d16e8fb7a0574098576`|
|外部证明重放结果|`ef42b0c6613aea8ed243af0e6aef66ace9ff2ccb19d865582d2342071dfcd49f`|

映射按键排序后使用不含空格和尾换行的紧凑 JSON 计算 SHA-256。重放行按模块名排序，格式为 `replaying 完整模块名`，每行以 LF 结束。下面的外部证明另存为 `ExternalPen.lean` 后可单独严格编译并以 `leanchecker -v ExternalPen` 重放。

```lean
module

public import StructureCompetition.PencilSelection.FiniteCover
public import StructureCompetition.PencilSelection.GenuineGuard

@[expose] public section
namespace ExternalPen
open Polynomial Submodule StructureCompetition StructureCompetition.PencilSelection StructureCompetition.SharedReadout
open scoped Polynomial ContDiff
noncomputable section
variable {P : Prefix} {F G v : ℝ[X]} {D : Chart} {a b : ℝ}

theorem real_chart (hF : F ∈ P.V*P.V) (hG : G ∈ P.V*P.V) (m : F.Monic) (u : G.Monic)
    (e : F.natDegree = 24) (f : G.natDegree = 20) :
    ∃ d : Chart, ∀ t : ℝ, squareAt P F G t (d.fiber P t) :=
  chart_exists P hF hG m u e f

theorem common_prefix (h : P.h ≠ 0) (hF : F ∈ P.V*P.V) (hG : G ∈ P.V*P.V)
    (m : F.Monic) (e : F.natDegree = 24) (f : G.natDegree = 20) :
    Program initial 4 P.V ∧
      (∀ p ∈ P.plane F G, ∃ S, Program initial 6 S ∧ P.V ≤ S ∧ p ∈ S) ∧
      (∃ S, Program P.V 3 S ∧ P.plane F G ≤ S) :=
  ⟨program_V P,fun _ hp => individually_six P h hF hG hp,
    simultaneously_three P h hF m e hG (by omega)⟩

theorem arbitrary_direction (h : P.h ≠ 0) (p : GoodRoot D P a) (q : GoodRoot D P b)
    (n : a ≠ b) (i : GoodInfinity D P) (d : Realizes P F G D) (w : v ∈ P.V) :
    ∀ u x y : ℝ, x ≠ 0 ∨ y ≠ 0 → ∀ R : ℝ,
    let A := F+C u*G+v
    ∃ δ ∈ P.D, ∃ ε ∈ P.D, C x*δ+C y*ε=0 ∧
      (∀ j : ℕ, 7 ≤ j → (A+δ).coeff j = A.coeff j ∧ (G+ε).coeff j = G.coeff j) ∧
      (∃ s t : ℝ, s ≠ t ∧ R < |s-t| ∧
        (∀ r ∈ ({s,t} : Set ℝ), ∃ f ∈ P.V, ∃ g ∈ P.V,
          (f.Monic ∧ f.natDegree=12) ∧ (g.Monic ∧ g.natDegree=12) ∧
          A+δ+C r*(G+ε)-f*g ∈ P.V)) ∧
      Program initial 6 (P.plane (A+δ) (G+ε)) ∧ C x*A+C y*G ∈ P.plane (A+δ) (G+ε) := by
  intro u x y hxy R
  obtain ⟨δ,hδ,ε,hε,h0,hi,⟨s,t,hst,hR,hs,ht⟩,hp,hm⟩ :=
    preserving_the_pencil h p q n i d w u x y hxy R
  refine ⟨δ,hδ,ε,hε,h0,hi,⟨s,t,hst,hR,?_⟩,hp,hm⟩
  intro r hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact hs
  · exact ht

theorem two_bounded (h : P.h ≠ 0) (p : GoodRoot D P a) (q : GoodRoot D P b)
    (n : a ≠ b) (i : GoodInfinity D P) (d : Realizes P F G D) (w : v ∈ P.V) (u R : ℝ) :
    let A := F+C u*G+v
    (∃ B : ℝ, 0 < B ∧ ∃ (U : Bool → Set Pair) (g : Bool → Pair → Selection),
      (∀ j, IsOpen (U j) ∧ (∀ z ∈ U j, ∀ k : ℝ, k ≠ 0 → k • z ∈ U j) ∧
        (∀ z ∈ U j, SelectsAt P A G R z (g j z) ∧ AnalyticSelection (g j) z ∧
          (∀ k, |(g j z).weights k| < B) ∧ (∀ k r, |((g j z).data A G k).coeff r| < B))) ∧
      (∀ z : Pair, z ≠ 0 → ∃ j, z ∈ U j)) ∧ FiniteArcs P A G R := by
  have ht := shifted_two_rules h p q n i d w u R
  refine ⟨?_,ht.arcs⟩
  obtain ⟨B,hB,U,g,hg,hc⟩ := ht
  exact ⟨B,hB,U,g,fun j => ⟨(hg j).opens,(hg j).saturated,
    fun z hz => ⟨(hg j).valid z hz,(hg j).regular z hz,(hg j).bound z hz⟩⟩,hc⟩

theorem one_fails (m : F.Monic) (u : G.Monic) (e : F.natDegree = 24) (f : G.natDegree = 20)
    (h : ∀ x y, mark P F G x → mark P F G y → x=y)
    (s t : ℝ → ℝ) (a : Continuous s) (b : Continuous t)
    (c : ∃ C : ℝ, ∀ x, |s x| ≤ C) (d : ∃ C : ℝ, ∀ x, |t x| ≤ C) :
    ¬ ∀ x : ℝ, atPositions P F G x (s x) (t x) :=
  no_single_rule m e u f h a b c d

theorem powers_of_two (U : Reg) (h : Program initial 6 U) :
    ∀ p ∈ U, p.natDegree ≤ 64 := program_degree h

theorem original_distance (x y : ℝ[X]) :
    rho24 x y = sInf {r : ℝ | ∃ V, Program initial 6 V ∧
      max (Metric.infDist (coefficients x) (image (V ⊓ belowRow 24)))
        (Metric.infDist (coefficients y) (image (V ⊓ belowRow 24))) = r} :=
  rho24_eq x y

theorem both_tests (h : P.h ≠ 0) (hF : F ∈ P.V*P.V) (hG : G ∈ P.V*P.V)
    (m : F.Monic) (u : G.Monic) (e : F.natDegree = 24) (f : G.natDegree = 20)
    (a : ratioAt F G 6 ≠ 0) (b : ratioAt F G 7 ≠ 0) (c : chi F G ≠ 0) (k : mixedMinor F G ≠ 0)
    (hw : image (P.plane F G) ∉ grass (programs 6)) :
    ∀ x ∈ P.plane F G, ∀ y ∈ P.plane F G, (0 < rho24 x y ↔ IndependentMod P.V x y) ∧
      (rho24 x y = 0 ↔ x.natDegree ≤ 24 ∧ y.natDegree ≤ 24 ∧
      ∃ S, Program initial 6 S ∧ x ∈ S ∧ y ∈ S) :=
  fun _ hx _ hy => pair_dichotomy ⟨m,e,u,f⟩ h hF hG ⟨a,b,c,k⟩ hw hx hy

theorem examples :
    mixedMinor ThreeShared.A ThreeShared.G = -87/512 ∧
    mixedMinor genuineF genuineG = 31/32 ∧
    (PairGuards ThreeShared.A ThreeShared.G ∧ 0 < rho24 ThreeShared.A ThreeShared.G ∧
       PairGuards genuineF genuineG ∧ rho24 genuineF genuineG = 0) :=
  ⟨shared_mixed,genuine_mixed,guarded_contrast⟩

theorem actual_witness :
    ∀ x ∈ ThreeShared.W, ∀ y ∈ ThreeShared.W,
      (0 < rho24 x y ↔ IndependentMod ThreeShared.V x y) ∧
      (rho24 x y = 0 ↔ Joint24 x y) :=
  fun _ hx _ hy => shared_pair_dichotomy hx hy

#print axioms real_chart
#print axioms common_prefix
#print axioms arbitrary_direction
#print axioms two_bounded
#print axioms one_fails
#print axioms powers_of_two
#print axioms original_distance
#print axioms both_tests
#print axioms examples
#print axioms actual_witness

end
end ExternalPen
```
