# 第十章二阶矩比较至核范数距离的第四关独立复验

## 核对范围

先依研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [MOMENT-COMPARISON.md](../../MOMENT-COMPARISON.md) 第 10–161 行及第 162–208 行重建命题，再对照代码。原稿 SHA-256 为 `9385cbc744d4168cfe00c41f678ea6d81714011524c97bec18949e0ad7941f25`。冻结代码取 Git 树 `55a4ba29d3f6197b9f3668ac72fbe74f9240f3df` 的 `StructureCompetition/Lean`。结论适用于 §§1–4 和 §5 式 (7)、(8)，含闭包、精确等号、任意概率空间和稠密实际输出集的区别。式 (9)、(10) 的全部最优矩阵分类和稳定性、§6 的半代数自动幂界及具体多项式族的比较映射均留在此次复验范围之外。

### 空间、二阶矩与对偶

`Cone` 只要求闭、实标量不变和张成整个有限维实内积空间。允许非凸输出并集。需要单位球有元素的定理显式使用非平凡空间，或已有单位向量见证。单点到整个锥的距离由 `miss` 给出。`Near x u` 取单位方向，采用 $d(x,K)^2+\langle x,u\rangle^2=1$，把两个符号视为同一条线。这与最小化 $\|x-au\|$ 中的任意实标量 $a$ 一致。

- `Conic.bounded` 通过带标签的有限和去掉线性相关项。`Cone.finite_moments` 吸收非负权的平方根后，至多使用 $\dim\operatorname{Sym}(E)$ 个实际向量。`moments_closed` 先给各项取统一迹上界。非负项的平方范数由迹控制，故有限个长度的有界分解组成紧集。未假定任意线性像封闭。
- `least` 是单位球面上二次型的下确界。最小点的本征向量性质在 `Rayleigh` 中证明。对偶约束限定自伴、在实际锥上非负和二次型不超过单位算子。`dual_max` 及 `dual_max_unit` 检查式 (1)，后者要求 $E_K^2\le1/2$。候选 $I-pp^t/(1-E_K^2)$ 使用最坏点，通用比较另用其缩放。`dual_equality` 针对任意最小本征方向及其每个最近方向，包含正交分量属于单位本征空间的结论。
- `nuclear` 使用自伴算子的全部本征值绝对值之和。`mass_minimal` 把映射费用确认为两侧核范数的最小非负算子上界。`norm_le_nuclear`、`nuclear_le_norm` 给出拓扑等价。故代码取对称算子子空间中的闭包，与核范数闭包一致。迹配对建立的 `pull` 在两端维数不同的情况下仍然成立。

### 比较、等号和反向见证

`preserves_iff`、`preserves_dual` 的测试分别为每个可达方向的秩一矩像属于目标矩锥、每个在目标锥上非负的对称形式拉回后在源锥上非负。没有要求映射保持全部正半定矩阵。对照例可取两个坐标轴的并作为源锥，映射 $\Phi(Z)=Z_{12}$ 的接收端为实直线。该映射消去全部源矩锥，对正半定矩阵 $(1,-1)(1,-1)^t$ 却取负值。若另加全正性，`psd_in_line` 确实迫使精确秩一和的每一项值域均落在该直线上。

`within` 的有限和允许各 $Z_i$ 为环境空间中的任意正半定矩阵。总费用是 $\sum_i\|\Phi_i\|_{1\to1}\operatorname{tr}Z_i$。`comparison` 在一处最坏方向测试这个有界费用集合的闭包，给 $E_L^2\le C R_K$，在 $E_L^2\le1/2$ 时给 $R_L\le C R_K$。后者再加 $C\ge1$ 才推出 $E_L\le\sqrt C E_K$。`qualitative` 先对费用取并，再取闭包。零误差推论可允许费用发散。`Conditioned` 和 `power_transfer` 使用给定的费用幂控制，包含 $R_K=0$ 的单独极限，未把幂控制的存在视作已证。

`transport_equality` 需要精确有限和以及总费用饱和。先证逐项迹配对下界均取等，再在正费用项得到最小本征值和值域条件。对其任意最小单位本征向量及任意最近方向，所有正权、非零的目标分解项归一化后都是最近方向，允许不同分解。外部再把 `reveals_exact` 的映射集合取为**给定列表的值域**，恢复列表中的位置、同一个最小本征向量和 $R_L/(C+R_L)$ 的距离下界。精确和式自动迫使正费用上界。只知闭包时，`reveals_closure` 的参数严格小于 $R_L/C$，未推出端点有见证。

### 式 (7) 和 (8)

- `moment_integrable` 先由平方可积证明向量外积可积。迹与 Bochner 积分交换。`moment_mem` 通过闭锥对偶处理任意底空间上的二阶矩。`moment_dominates` 在概率测度下逐个线性泛函证明二阶矩减均值外积为正半定。`moments_probability` 反向把任意有限分解转为概率律，单独处理零矩。无有限支撑的输入限制。
- `best_noise` 与 `sampling_minimum` 两侧均为 `IsLeast`。极性给下界，$p/g(p)$ 在单位输出的凸包中，因而有限混合放大 $g(p)$ 后同时得到精确均值和最优能量。`maximum_gauge` 还给出整个单位球上的最大平方规范 $1/(1-E_K^2)$。
- `Physical` 要求实际集合 $S$ 在标量作用下封闭且 $\overline S=K$。利用有限维凸集与闭包内部相同，任意 $a>g(p)$ 均有实际集合上的**精确**均值 $p$、能量 $a^2$。因此取 `IsGLB`。例如在平面上只取所有有理斜率直线，闭包是全空间。无理斜率单位向量的下确界为 1，达到 1 则零方差迫使常值，不能由这个实际集合实现。此例排除了把下确界加强为最小值。
- `distance` 对全部 $M_K$ 取核范数距离，不要求逼近矩阵支配目标。构造上界时可选支配矩阵，此时核范数恰为迹差。最坏方向的对偶证人给反向界。谱分解把上界推广到所有迹一正半定矩阵。`distance_maxima` 在 $E_K^2\le1/2$ 时分别证明两个最大值等于 $R_K$。若误差平方更大，$R_K>1$，而零矩给出的距离至多 1，故此处的阈值有实质作用。

## 机器复现

归档 `chapter10e-lean.tar` 的 SHA-256 为 `181e86848e974abcc6c39612762c0b1c4c752462edf41b65e29ea564e9506825`。从两个入口递归取得 29 个业务模块，仅把这些源码、两个入口及三项配置写入新目录。核对无项目对象，逐文件比较归档和冻结 Git 树原字节。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，复核清单九项依赖的提交和跟踪状态。只复用固定依赖包。以新目录、依赖对象目录和工具链为搜索路径，按拓扑顺序逐源执行

```bash
export LEAN_NUM_THREADS=1
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dformat.width=1000000 -o "$file.olean" "$file.lean"
flock "$HOME/mf25-4371/heavy-replay.lock" leanchecker -v "$module"
```

31 份程序源码无禁用证明构造。两个入口均未新增常量。第一遍用 `import all` 载入 29 个业务模块，逐个枚举环境中的模块常量，逐名核对 `collectAxioms` 和 `#print axioms`。第二遍载入 31 个模块，逐项核对同一集合。按源码行号和名称找到的 233 项具名证明与公开公理入口完全一致。业务模块共 424 项常量，含 360 项定理常量。410 项使用 `propext`、`Classical.choice`、`Quot.sound`，7 项仅依赖 `propext` 与 `Quot.sound`，7 项仅依赖 `propext`。233 项公开证明全部只用这三项标准公理。

31 次 `leanchecker` 调用均成功。逐份日志核对预期模块集合，业务总入口同时重放同名前缀的 29 个子模块，其余每次恰好重放指定的一项，合计 60 行。重放前后核对 93 份项目对象及全部源摘要一致。下附 10 个外部重述只导入业务入口，严格独立编译并另行重放 `IndependentTargets`，10 项公理打印均限于上述三项。外部测试未并入包内常量数。

|复算对象|SHA-256|
|---|---|
|29 个业务源| `ab3280a4972c3b06764817be11ed276be2bb7ccfeb23319f75d26cb6d31beab8` |
|31 个 Lean 源| `0cbe85e3cc1f40a44d7b5598602bc621d9118e5ac3493b9b88f15153dc2bb96b` |
|另计 lean-toolchain、lakefile.toml 与 lake-manifest.json| `eb81595819ad0b61c06977a000e4a291708d81099b58566d8fadc62ca277663b` |
|233 项公开公理输出| `2c7d015cf0b65d56d36641e2f7a2573bc1f8faa505651d451bfb3121cfcd6e26` |
|424 项逐常量记录| `9b798a598945088b0267c9ae5bfc0002fc46566dafbd1d447fc122788dc5a37e` |
|60 行重放日志，保留重复、按行升序及 LF| `b054978f5afb4e90f414dd03d9f2c63c5b587f0b6c41181ba0d7b1163a0c47d0` |
|独立外部声明 `IndependentTargets.lean`| `438eefde5b4e3c806cce767faa9a9bfadf522cd6f35542106ec5708c9cd647fc` |
|外部公理输出| `5cfc05e1fb25ea18223f295f1bb4759a2212b343dcab28c5f3dabbb2ac00b9d7` |

文件组摘要按 Lean 根目录下的相对路径升序逐行记录小写 SHA-256、两个空格、正斜线相对路径及 LF。逐常量记录按升序导入全部业务模块，再按 Lean 环境遍历顺序记录 `module,name,line,theorem,axioms`。行号取声明选择范围起始行。用 Python `json.dumps(rows,sort_keys=True,ensure_ascii=False,indent=2)` 追加 LF 后取 UTF-8 摘要。

## 外部重述源码

```lean
module

public import StructureCompetition.MomentComparison

public section
namespace MomentReview
open StructureCompetition.MomentComparison MeasureTheory
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Cone E} {L : Cone F} {p : F} {C : ℝ}

theorem dual_map (Φ : Sym E →ₗ[ℝ] Sym F) :
    (∀ x ∈ K.carrier, Φ (atom x) ∈ L.moments) ↔
      ∀ Q : Sym F, (∀ y ∈ L.carrier, 0 ≤ quad Q y) →
        ∀ x ∈ K.carrier, 0 ≤ quad (pull Φ Q) x :=
  preserves_iff.symm.trans preserves_dual

theorem closure_vote (A : Set (Sym E →ₗ[ℝ] Sym F))
    (hm : ∀ Φ ∈ A, ∀ x ∈ K.carrier, Φ (atom x) ∈ L.moments)
    (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (h : atom p ∈ closure {Y | ∃ (n : ℕ) (Φ : Fin n → Sym E →ₗ[ℝ] Sym F)
      (Z : Fin n → Sym E), (∀ i, Φ i ∈ A) ∧ (∀ i, PSD (Z i)) ∧
      ∑ i, mass (Φ i) * tr (Z i) ≤ C ∧ ∑ i, Φ i (Z i) = Y}) :
    L.error^2 ≤ C * (K.error^2/(1-K.error^2)) ∧
    (L.error^2 ≤ 1/2 → L.error^2/(1-L.error^2) ≤ C * (K.error^2/(1-K.error^2))) :=
  comparison (fun Φ hΦ => preserves_iff.mpr (hm Φ hΦ)) hp hw h

theorem unbounded (A : Set (Sym E →ₗ[ℝ] Sym F))
    (hm : ∀ Φ ∈ A, ∀ x ∈ K.carrier, Φ (atom x) ∈ L.moments)
    (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (h : atom p ∈ closure (⋃ c : ℝ, within A c)) (h0 : K.error = 0) :
    L.error = 0 := qualitative (fun Φ hΦ => preserves_iff.mpr (hm Φ hΦ)) hp hw h h0

variable {n : ℕ} (Φ : Fin n → Sym E →ₗ[ℝ] Sym F) (Z : Fin n → Sym E)

theorem reverse_in_given_list (hm : ∀ i, Set.MapsTo (Φ i) K.moments L.moments)
    (hz : ∀ i, PSD (Z i)) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (he : 0 < L.error)
    (hc : ∑ i, mass (Φ i)*tr (Z i) ≤ C) (hs : ∑ i, Φ i (Z i) = atom p) :
    ∃ i, 0 < mass (Φ i) ∧
      L.ratio/C ≤ -least (pull (Φ i) (L.candidate p) : Op E) / mass (Φ i) ∧
      ∃ x : E, ‖x‖ = 1 ∧ (pull (Φ i) (L.candidate p) : Op E) x =
        least (pull (Φ i) (L.candidate p) : Op E) • x ∧
        L.ratio/(C+L.ratio) ≤ K.miss x ^ 2 := by
  have ha : Admissible K L (Set.range Φ) := by rintro _ ⟨i,rfl⟩; exact hm i
  have h : atom p ∈ within (Set.range Φ) C :=
    ⟨n,Φ,Z,fun i => Set.mem_range_self i,hz,hc,hs⟩
  have cp : 0 < C := by
    have bound := (comparison ha hp hw (subset_closure h)).1
    exact pos_of_mul_pos_left ((sq_pos_of_pos he).trans_le bound) K.ratio_nonneg
  obtain ⟨_,⟨i,rfl⟩,hm',hmin,x,hx,eq,dist⟩ := reveals_exact ha hp hw hl he cp h
  refine ⟨i,hm',hmin,x,hx,eq,?_⟩
  have pp : 0 < C+L.ratio := add_pos_of_pos_of_nonneg cp L.ratio_nonneg
  have nn : 0 < 1+L.ratio/C := add_pos_of_pos_of_nonneg one_pos (div_nonneg L.ratio_nonneg cp.le)
  convert dist using 1
  field_simp

theorem all_contacts (hm : ∀ i, Set.MapsTo (Φ i) K.moments L.moments)
    (hz : ∀ i, PSD (Z i)) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (hs : ∑ i, Φ i (Z i) = atom p)
    (he : L.ratio = (∑ i, mass (Φ i)*tr (Z i))*K.ratio)
    (i : Fin n) (hc : mass (Φ i) * tr (Z i) ≠ 0) :
    let Q : Op E := pull (Φ i) (L.candidate p)
    least Q = -(K.ratio * mass (Φ i)) ∧
    (∀ x, Q ((Z i : Op E) x) = least Q • (Z i : Op E) x) ∧
    ∀ x, ‖x‖ = 1 → Q x = least Q • x →
      K.miss x = K.error ∧ ∀ u, K.Near x u →
        observe (L.candidate p) (Φ i (atom u)) = 0 ∧
        ∀ (m : ℕ) (v : Fin m → F) (w : Fin m → ℝ),
          (∀ j, v j ∈ L.carrier) → (∀ j, 0 ≤ w j) →
          ∑ j, w j • atom (v j) = Φ i (atom u) →
          ∀ j, w j ≠ 0 → v j ≠ 0 → L.Near p (NormedSpace.normalize (v j)) := by
  obtain ⟨ev,rg,ct⟩ := transport_equality hm hz hp hw hl hs he i hc
  dsimp only
  rw [ev]
  exact ⟨rfl,rg,ct⟩

variable [Nontrivial E] {q : E}

theorem arbitrary_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Ω → E) (hq : ‖q‖ = 1) (ha : AEStronglyMeasurable U μ)
    (hi : Integrable (fun x => ‖U x‖^2) μ) (hk : ∀ᵐ x ∂μ, U x ∈ K.carrier)
    (hm : ∫ x, U x ∂μ = q) :
    (∫ x, atom (U x) ∂μ) ∈ K.moments ∧ PSD ((∫ x, atom (U x) ∂μ) - atom q) ∧
      K.gaugeAt q ^ 2 ≤ ∫ x, ‖U x‖^2 ∂μ := by
  have hh := moment_dominates ha hi
  rw [hm] at hh
  exact ⟨moment_mem ha hi hk,hh,K.sampling_lower hq ha hi hk hm⟩

theorem matrix_min (K : Cone E) (hq : ‖q‖ = 1) :
    IsLeast {c : ℝ | ∃ Z ∈ K.moments, PSD (Z-atom q) ∧ tr Z = c} (K.gaugeAt q^2) :=
  K.best_noise hq

theorem both_max (hs : K.error^2 ≤ 1/2) :
    IsGreatest {t | ∃ x : E, ‖x‖ = 1 ∧ K.distance (atom x) = t} K.ratio ∧
    IsGreatest {t | ∃ Z : Sym E, PSD Z ∧ tr Z = 1 ∧ K.distance Z = t} K.ratio :=
  K.distance_maxima hs

variable [MeasurableSpace E] [BorelSpace E]

theorem closed_min (K : Cone E) (hq : ‖q‖ = 1) :
    IsLeast {c : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ K.carrier) ∧ Integrable (fun x => ‖x‖^2) μ ∧
      ∫ x, x ∂μ = q ∧ ∫ x, ‖x‖^2 ∂μ = c} (K.gaugeAt q ^ 2) := K.sampling_minimum hq

theorem physical_glb {S : Set E} (hd : closure S = K.carrier)
    (hm : ∀ (a : ℝ) {x}, x ∈ S → a • x ∈ S) (hq : ‖q‖ = 1) :
    IsGLB {c : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ S) ∧ Integrable (fun x => ‖x‖^2) μ ∧
      ∫ x, x ∂μ = q ∧ ∫ x, ‖x‖^2 ∂μ = c} (K.gaugeAt q ^ 2) :=
  Cone.Physical.sampling_infimum ⟨hd,hm⟩ hq

end MomentReview

#print axioms MomentReview.dual_map
#print axioms MomentReview.closure_vote
#print axioms MomentReview.unbounded
#print axioms MomentReview.reverse_in_given_list
#print axioms MomentReview.all_contacts
#print axioms MomentReview.arbitrary_law
#print axioms MomentReview.matrix_min
#print axioms MomentReview.both_max
#print axioms MomentReview.closed_min
#print axioms MomentReview.physical_glb
```
