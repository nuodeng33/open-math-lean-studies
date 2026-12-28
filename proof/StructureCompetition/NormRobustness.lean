module

public import StructureCompetition.FiniteCover
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Norm-Robust Strict Advantage (Theorem 3 & Smooth-Norm Boundary of `INTRINSIC.md` §3)

Formalizes §3 of `StructureCompetition/INTRINSIC.md`:
- `RealNorm X`: norms on a real vector space `X`, together with the type alias `WithNorm N`
  carrying the canonical `NormedAddCommGroup`, `NormedSpace ℝ`, and `FiniteDimensional ℝ`
  instances induced by `N`.
- Equivalence of every `RealNorm X` with the ambient norm on finite-dimensional `X`.
- Comparable norms factor bound: if `c N₁(x) ≤ N₂(x) ≤ C N₁(x)`, conic errors change
  by factors between `c / C` and `C / c`.
- **Theorem 3 (`theorem3_norm_robust_strict_advantage`)**: for finitely many closed cones
  `B_h` containing `0` (invariant under nonnegative dilations) in finite-dimensional `X ≠ 0`,
  and any `j ≥ 1`, `W_j > W_∞` for every norm on `X` iff `⋃ h, B_h = X` and no `j`
  of the `B_h` cover `X` (explicitly constructing `N(tu + v) = |t| + M ‖v‖_V`).
- **§3 Boundary Theorem (`boundary_smooth_norm_iff_span`)**: for finitely many closed
  centrally-symmetric cones containing `0` and a norm differentiable off zero,
  `W_∞ < 1 ↔ span ℝ (⋃ h, B_h) = ⊤`, together with the smooth-norm strict advantage corollary.
-/

@[expose] public section

namespace StructureCompetition

section RealNormDef

/-- A norm on a real vector space `X`, represented as a bundled structure to allow
quantification over all norms on `X`. -/
structure RealNorm (X : Type*) [AddCommGroup X] [Module ℝ X] where
  toFun : X → ℝ
  map_add_le' : ∀ x y : X, toFun (x + y) ≤ toFun x + toFun y
  map_smul' : ∀ (c : ℝ) (x : X), toFun (c • x) = |c| * toFun x
  eq_zero_of_map_eq_zero' : ∀ x : X, toFun x = 0 → x = 0

namespace RealNorm

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

instance : CoeFun (RealNorm X) (fun _ => X → ℝ) := ⟨RealNorm.toFun⟩

lemma map_zero (N : RealNorm X) : N 0 = 0 := by
  have h := N.map_smul' 0 0
  simp at h
  exact h

lemma map_neg (N : RealNorm X) (x : X) : N (-x) = N x := by
  have h := N.map_smul' (-1) x
  simp at h
  exact h

lemma nonneg (N : RealNorm X) (x : X) : 0 ≤ N x := by
  have h : N (x + (-x)) ≤ N x + N (-x) := N.map_add_le' x (-x)
  rw [add_neg_cancel, N.map_zero, N.map_neg] at h
  linarith

lemma pos_of_ne_zero (N : RealNorm X) {x : X} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (N.nonneg x) (fun h => hx (N.eq_zero_of_map_eq_zero' x h.symm))

/-- Extract a `RealNorm X` from an existing `NormedSpace ℝ X`. -/
def ofNormedSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : RealNorm X where
  toFun := norm
  map_add_le' := norm_add_le
  map_smul' := fun c x => by rw [norm_smul, Real.norm_eq_abs]
  eq_zero_of_map_eq_zero' := fun _ h => norm_eq_zero.mp h

end RealNorm

/-- Type alias of `X` equipped with the norm `N : RealNorm X`. -/
def WithNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (_N : RealNorm X) : Type _ := X

namespace WithNorm

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (N : RealNorm X)

/-- Equivalence `X ≃ WithNorm N`. -/
def ofX : X ≃ WithNorm N := Equiv.refl X

/-- Equivalence `WithNorm N ≃ X`. -/
def toX : WithNorm N ≃ X := Equiv.refl X

instance : AddCommGroup (WithNorm N) := inferInstanceAs (AddCommGroup X)
instance : Module ℝ (WithNorm N) := inferInstanceAs (Module ℝ X)
instance [Nontrivial X] : Nontrivial (WithNorm N) := inferInstanceAs (Nontrivial X)
instance [FiniteDimensional ℝ X] : FiniteDimensional ℝ (WithNorm N) :=
  inferInstanceAs (FiniteDimensional ℝ X)

instance : Norm (WithNorm N) := ⟨fun x => N (toX N x)⟩

/-- Core axioms for `WithNorm N`. -/
theorem core : NormedSpace.Core ℝ (WithNorm N) where
  norm_nonneg x := N.nonneg (toX N x)
  norm_eq_zero_iff x := ⟨N.eq_zero_of_map_eq_zero' (toX N x), fun h => h ▸ N.map_zero⟩
  norm_smul c x := by
    change N (c • toX N x) = |c| * N (toX N x)
    exact N.map_smul' c (toX N x)
  norm_triangle x y := N.map_add_le' (toX N x) (toX N y)

noncomputable instance : NormedAddCommGroup (WithNorm N) :=
  NormedAddCommGroup.ofCore (core N)

noncomputable instance : NormedSpace ℝ (WithNorm N) :=
  NormedSpace.ofCore (core N)

lemma norm_eq (x : WithNorm N) : ‖x‖ = N (toX N x) := rfl

lemma dist_eq (x y : WithNorm N) : dist x y = N (toX N x - toX N y) := by
  rw [dist_eq_norm]; rfl

/-- `W_j` for family `B : ι → Set X` tested on the unit sphere of `N`. -/
noncomputable def W_norm {ι : Type*} (B : ι → Set X) (j : ℕ) : ℝ :=
  W (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1) j

/-- `W_∞` for family `B : ι → Set X` tested on the unit sphere of `N`. -/
noncomputable def W_inf_norm {ι : Type*} (B : ι → Set X) : ℝ :=
  W_inf (fun h => ofX N '' B h) (Metric.sphere (0 : WithNorm N) 1)

end WithNorm

end RealNormDef

section NormEquivalence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Every `RealNorm X` on a finite-dimensional real normed space is equivalent to the
ambient norm: `∃ c > 0, C > 0, ∀ x, c ‖x‖ ≤ N x ∧ N x ≤ C ‖x‖`. -/
theorem RealNorm.equiv_ambient (N : RealNorm X) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : X, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ X
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ x : X, N x ≤ C * ‖x‖ := by
    have hbdd : ∀ i, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ x : X, |b.repr x i| ≤ M_i * ‖x‖ := fun i => by
      let f : X →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
      exact ⟨‖f‖, norm_nonneg f, fun x => by
        have := f.le_opNorm x
        simpa [f, Real.norm_eq_abs, Module.Basis.coord_apply] using this⟩
    choose M hM_nonneg hM_le using hbdd
    let C : ℝ := 1 + ∑ i, M i * N (b i)
    have hC_pos : 0 < C := by
      have hsum : 0 ≤ ∑ i, M i * N (b i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hM_nonneg i) (N.nonneg (b i)))
      linarith
    refine ⟨C, hC_pos, fun x => ?_⟩
    have hsum_eq : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    have htri : ∀ (s : Finset (Fin (Module.finrank ℝ X))) (g : Fin (Module.finrank ℝ X) → X),
        N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [N.map_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (N.map_add_le' _ _).trans (add_le_add le_rfl ih)
    calc N x = N (∑ i, b.repr x i • b i) := by rw [← hsum_eq]
      _ ≤ ∑ i, N (b.repr x i • b i) := htri Finset.univ _
      _ = ∑ i, |b.repr x i| * N (b i) :=
          Finset.sum_congr rfl (fun i _ => N.map_smul' _ _)
      _ ≤ ∑ i, (M i * ‖x‖) * N (b i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hM_le i x) (N.nonneg _))
      _ = (∑ i, M i * N (b i)) * ‖x‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ C * ‖x‖ := by
          have : ∑ i, M i * N (b i) ≤ C := by simp [C]
          exact mul_le_mul_of_nonneg_right this (norm_nonneg x)
  obtain ⟨C, hC_pos, hC_le⟩ := hupper
  have hN_cont : Continuous (fun x : X => N x) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / C, div_pos hε hC_pos, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : N y - N x ≤ C * dist y x := by
      have hsub : N y ≤ N (y - x) + N x := by
        simpa [sub_add_cancel] using N.map_add_le' (y - x) x
      have hle : N (y - x) ≤ C * ‖y - x‖ := hC_le (y - x)
      rw [← dist_eq_norm] at hle
      linarith
    have h2 : N x - N y ≤ C * dist y x := by
      have hsub : N x ≤ N (x - y) + N y := by
        simpa [sub_add_cancel] using N.map_add_le' (x - y) y
      have hle : N (x - y) ≤ C * ‖x - y‖ := hC_le (x - y)
      rw [← dist_eq_norm, dist_comm] at hle
      linarith
    have hCdist : C * dist y x < ε := by
      calc C * dist y x < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    constructor <;> linarith
  by_cases hnt : Nontrivial X
  · have hS_comp : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : X) 1).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    obtain ⟨u, huS, hmin⟩ := hS_comp.exists_isMinOn hS_ne hN_cont.continuousOn
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0] at huS
      simp at huS
    have hc_pos : 0 < N u := N.pos_of_ne_zero hu_ne
    refine ⟨N u, C, hc_pos, hC_pos, fun x => ⟨?_, hC_le x⟩⟩
    by_cases hx0 : x = 0
    · simp [hx0, N.map_zero]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : N u ≤ N (‖x‖⁻¹ • x) := hmin hx_sph
      rw [N.map_smul', abs_of_pos (inv_pos.mpr hnorm_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hnorm_pos.le
      calc N u * ‖x‖ ≤ ‖x‖⁻¹ * N x * ‖x‖ := hmul
        _ = N x := by field_simp [hnorm_pos.ne']
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, C, one_pos, hC_pos, fun x => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0, N.map_zero]

/-- If `S` is closed in the ambient topology of finite-dimensional `X`, then `WithNorm.ofX N '' S`
is closed in `WithNorm N`. -/
lemma WithNorm.isClosed_image (N : RealNorm X) {S : Set X} (hS : IsClosed S) :
    IsClosed (WithNorm.ofX N '' S) := by
  obtain ⟨c, _, hc_pos, _, hequiv⟩ := N.equiv_ambient
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx_compl : WithNorm.toX N x ∈ Sᶜ := fun hmem =>
    hx ⟨WithNorm.toX N x, hmem, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS.isOpen_compl (WithNorm.toX N x) hx_compl
  refine ⟨c * r, mul_pos hc_pos hr_pos, fun y hy => ?_⟩
  intro hy_im
  obtain ⟨z, hzS, hzy⟩ := hy_im
  have hz_eq : WithNorm.toX N y = z := hzy.symm
  have hy_lt : N (WithNorm.toX N y - WithNorm.toX N x) < c * r := by
    simpa [Metric.mem_ball, WithNorm.dist_eq] using hy
  have hle : c * ‖WithNorm.toX N y - WithNorm.toX N x‖ ≤
      N (WithNorm.toX N y - WithNorm.toX N x) := (hequiv _).1
  have hdist_lt : dist (WithNorm.toX N y) (WithNorm.toX N x) < r := by
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hy_lt) hc_pos.le
  exact hr_sub hdist_lt (hz_eq ▸ hzS)

end NormEquivalence

section ComparableNorms

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]

/-- Comparable norms factor bound (§3 remark): for cones `B_h` invariant under
nonnegative dilations and two norms satisfying `c * N₁ x ≤ N₂ x ≤ C * N₁ x` (`0 < c ≤ C`),
every conic error `W_j` and `W_∞` scales by at most `C / c`. -/
theorem comparable_norms_error_le {ι : Type*} [Nonempty ι]
    (B : ι → Set X) (hB_ne : ∀ h, (B h).Nonempty)
    (hB_cone : ∀ h (t : ℝ), 0 ≤ t → ∀ x ∈ B h, t • x ∈ B h)
    (N₁ N₂ : RealNorm X)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ x : X, c * N₁ x ≤ N₂ x ∧ N₂ x ≤ C * N₁ x) :
    (∀ j ≥ 1, WithNorm.W_norm N₂ B j ≤ (C / c) * WithNorm.W_norm N₁ B j) ∧
    WithNorm.W_inf_norm N₂ B ≤ (C / c) * WithNorm.W_inf_norm N₁ B := by
  have hK₁ : IsCompact (Metric.sphere (0 : WithNorm N₁) 1) := isCompact_sphere 0 1
  have hK₂ : IsCompact (Metric.sphere (0 : WithNorm N₂) 1) := isCompact_sphere 0 1
  have hK₁ne : (Metric.sphere (0 : WithNorm N₁) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : WithNorm N₁)
    exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hK₂ne : (Metric.sphere (0 : WithNorm N₂) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : WithNorm N₂)
    exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hdiv_pos : 0 < C / c := div_pos hC hc
  let S₁ : ι → Set (WithNorm N₁) := fun h => WithNorm.ofX N₁ '' B h
  let S₂ : ι → Set (WithNorm N₂) := fun h => WithNorm.ofX N₂ '' B h
  have hpoint : ∀ (h : ι) (x : WithNorm N₂), x ∈ Metric.sphere (0 : WithNorm N₂) 1 →
      strategyErr S₂ h x ≤
      (C / c) * strategyErr S₁ h (WithNorm.ofX N₁ ((N₁ (WithNorm.toX N₂ x))⁻¹ • WithNorm.toX N₂ x)) := by
    intro h x hx2
    set v : X := WithNorm.toX N₂ x
    have hv_norm2 : N₂ v = 1 := by simpa [Metric.mem_sphere, WithNorm.norm_eq, v] using hx2
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, N₂.map_zero] at hv_norm2; norm_num at hv_norm2
    have hN1_pos : 0 < N₁ v := N₁.pos_of_ne_zero hv_ne
    have hN1_bound : N₁ v ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      have := (hcomp v).1
      linarith
    rw [strategyErr_eq_infDist_S, strategyErr_eq_infDist_S]
    rw [← div_le_iff₀' hdiv_pos]
    rw [Metric.le_infDist ((hB_ne h).image (WithNorm.ofX N₁))]
    rintro _ ⟨y, hyB, rfl⟩
    rw [div_le_iff₀' hdiv_pos]
    have hy_scaled : WithNorm.ofX N₂ (N₁ v • y) ∈ S₂ h :=
      ⟨N₁ v • y, hB_cone h (N₁ v) hN1_pos.le y hyB, rfl⟩
    calc Metric.infDist x (S₂ h)
        ≤ dist x (WithNorm.ofX N₂ (N₁ v • y)) := Metric.infDist_le_dist_of_mem hy_scaled
      _ = N₂ (v - N₁ v • y) := by rw [WithNorm.dist_eq]; rfl
      _ ≤ C * N₁ (v - N₁ v • y) := (hcomp _).2
      _ = C * N₁ (N₁ v • ((N₁ v)⁻¹ • v - y)) := by
          congr 2; rw [smul_sub, smul_inv_smul₀ hN1_pos.ne']
      _ = (C * N₁ v) * N₁ ((N₁ v)⁻¹ • v - y) := by
          rw [N₁.map_smul', abs_of_pos hN1_pos]; ring
      _ ≤ (C * (1 / c)) * N₁ ((N₁ v)⁻¹ • v - y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1_bound hC.le) (N₁.nonneg _)
      _ = (C / c) * dist (WithNorm.ofX N₁ ((N₁ v)⁻¹ • v)) (WithNorm.ofX N₁ y) := by
          rw [WithNorm.dist_eq]
          change (C * (1 / c)) * N₁ ((N₁ v)⁻¹ • v - y) = (C / c) * N₁ ((N₁ v)⁻¹ • v - y)
          ring
  constructor
  · intro j hj
    unfold WithNorm.W_norm
    rw [← div_le_iff₀' hdiv_pos]
    apply le_csInf (W_set_nonempty S₁ _ hj)
    rintro r ⟨T, hT, hcard, rfl⟩
    rw [div_le_iff₀' hdiv_pos]
    refine (W_le_menuErr S₂ hK₂ hK₂ne T hT hcard).trans ?_
    rw [menuErr_le_iff S₂ hK₂ne T hT _ hK₂]
    intro x hx2
    set v : X := WithNorm.toX N₂ x
    have hv_norm2 : N₂ v = 1 := by simpa [Metric.mem_sphere, WithNorm.norm_eq, v] using hx2
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, N₂.map_zero] at hv_norm2; norm_num at hv_norm2
    have hN1_pos : 0 < N₁ v := N₁.pos_of_ne_zero hv_ne
    let x₁ : WithNorm N₁ := WithNorm.ofX N₁ ((N₁ v)⁻¹ • v)
    have hx₁ : x₁ ∈ Metric.sphere (0 : WithNorm N₁) 1 := by
      change dist x₁ 0 = 1
      rw [dist_zero_right, WithNorm.norm_eq]
      change N₁ ((N₁ v)⁻¹ • v) = 1
      rw [N₁.map_smul', abs_of_pos (inv_pos.mpr hN1_pos), inv_mul_cancel₀ hN1_pos.ne']
    obtain ⟨h, hhT, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun h => strategyErr S₁ h x₁)
    have h1 : menuPointErr S₂ T hT x ≤ strategyErr S₂ h x :=
      Finset.inf'_le (f := fun h => strategyErr S₂ h x) hhT
    have h2 : strategyErr S₂ h x ≤ (C / c) * strategyErr S₁ h x₁ := hpoint h x hx2
    have h3 : strategyErr S₁ h x₁ ≤ menuErr S₁ (Metric.sphere (0 : WithNorm N₁) 1) T hT := by
      have : menuPointErr S₁ T hT x₁ = strategyErr S₁ h x₁ := hmin
      rw [← this]
      exact menuPointErr_le_menuErr S₁ hK₁ T hT hx₁
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hdiv_pos.le))
  · unfold WithNorm.W_inf_norm
    apply csSup_le (hK₂ne.image _)
    rintro _ ⟨x, hx2, rfl⟩
    dsimp only
    set v : X := WithNorm.toX N₂ x
    have hv_norm2 : N₂ v = 1 := by simpa [Metric.mem_sphere, WithNorm.norm_eq, v] using hx2
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, N₂.map_zero] at hv_norm2; norm_num at hv_norm2
    have hN1_pos : 0 < N₁ v := N₁.pos_of_ne_zero hv_ne
    have hN1_bound : N₁ v ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      have := (hcomp v).1
      linarith
    let x₁ : WithNorm N₁ := WithNorm.ofX N₁ ((N₁ v)⁻¹ • v)
    have hx₁ : x₁ ∈ Metric.sphere (0 : WithNorm N₁) 1 := by
      change dist x₁ 0 = 1
      rw [dist_zero_right, WithNorm.norm_eq]
      change N₁ ((N₁ v)⁻¹ • v) = 1
      rw [N₁.map_smul', abs_of_pos (inv_pos.mpr hN1_pos), inv_mul_cancel₀ hN1_pos.ne']
    have hU₁_ne : (⋃ h, S₁ h).Nonempty := by
      obtain ⟨h₀⟩ := ‹Nonempty ι›
      obtain ⟨y, hy⟩ := hB_ne h₀
      exact ⟨WithNorm.ofX N₁ y, Set.mem_iUnion.mpr ⟨h₀, y, hy, rfl⟩⟩
    have hstep : Metric.infDist x (⋃ h, S₂ h) ≤ (C / c) * Metric.infDist x₁ (⋃ h, S₁ h) := by
      rw [← div_le_iff₀' hdiv_pos]
      rw [Metric.le_infDist hU₁_ne]
      intro y₁ hyU₁
      obtain ⟨h, hyh⟩ := Set.mem_iUnion.mp hyU₁
      obtain ⟨y, hyB, rfl⟩ := hyh
      rw [div_le_iff₀' hdiv_pos]
      have hy_scaled : WithNorm.ofX N₂ (N₁ v • y) ∈ ⋃ h, S₂ h :=
        Set.mem_iUnion.mpr ⟨h, N₁ v • y, hB_cone h (N₁ v) hN1_pos.le y hyB, rfl⟩
      calc Metric.infDist x (⋃ h, S₂ h)
          ≤ dist x (WithNorm.ofX N₂ (N₁ v • y)) := Metric.infDist_le_dist_of_mem hy_scaled
        _ = N₂ (v - N₁ v • y) := by rw [WithNorm.dist_eq]; rfl
        _ ≤ C * N₁ (v - N₁ v • y) := (hcomp _).2
        _ = C * N₁ (N₁ v • ((N₁ v)⁻¹ • v - y)) := by
            congr 2; rw [smul_sub, smul_inv_smul₀ hN1_pos.ne']
        _ = (C * N₁ v) * N₁ ((N₁ v)⁻¹ • v - y) := by
            rw [N₁.map_smul', abs_of_pos hN1_pos]; ring
        _ ≤ (C * (1 / c)) * N₁ ((N₁ v)⁻¹ • v - y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1_bound hC.le) (N₁.nonneg _)
        _ = (C / c) * dist x₁ (WithNorm.ofX N₁ y) := by
            rw [WithNorm.dist_eq]
            change (C * (1 / c)) * N₁ ((N₁ v)⁻¹ • v - y) = (C / c) * N₁ ((N₁ v)⁻¹ • v - y)
            ring
    unfold globalClosure
    rw [Metric.infDist_closure]
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hdiv_pos.le)
    rw [← Metric.infDist_closure]
    exact le_csSup
      (hK₁.image (continuous_infDist_globalClosure S₁)).bddAbove
      ⟨x₁, hx₁, rfl⟩

end ComparableNorms

section Theorem3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]

/-- **Theorem 3 (Which strict advantages survive every norm, §3 of `INTRINSIC.md`)**:
Suppose `B_h` are finitely many closed cones in finite-dimensional `X ≠ 0` containing `0`
and invariant under nonnegative dilations. Test on the unit sphere of each norm.
For every fixed integer `j ≥ 1`, the following are equivalent:
1. `W_∞ < W_j` for every norm on `X`.
2. `⋃ h, B_h = X` and no `j` of the `B_h` cover `X`. -/
theorem theorem3_norm_robust_strict_advantage {ι : Type*} [Finite ι] [Nonempty ι]
    (B : ι → Set X)
    (hB_closed : ∀ h, IsClosed (B h))
    (hB_zero : ∀ h, (0 : X) ∈ B h)
    (hB_cone : ∀ h (t : ℝ), 0 ≤ t → ∀ x ∈ B h, t • x ∈ B h)
    {j : ℕ} (hj : 1 ≤ j) :
    (∀ N : RealNorm X, WithNorm.W_inf_norm N B < WithNorm.W_norm N B j) ↔
      (⋃ h, B h) = Set.univ ∧
        ∀ T : Finset ι, T.Nonempty → T.card ≤ j → (⋃ h ∈ T, B h) ≠ Set.univ := by
  constructor
  · -- (1) → (2)
    intro hall
    have hcov : (⋃ h, B h) = Set.univ := by
      by_contra hnot
      obtain ⟨u, hu_not⟩ := Set.nonempty_compl.mpr hnot
      rw [Set.mem_compl_iff] at hu_not
      have hu_ne : u ≠ 0 := by
        intro h0
        obtain ⟨h₀⟩ := ‹Nonempty ι›
        exact hu_not (Set.mem_iUnion.mpr ⟨h₀, h0 ▸ hB_zero h₀⟩)
      -- Split X = ℝ u ⊕ V via a continuous linear functional φ with φ u = 1
      obtain ⟨ψ, -, hψ_u⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu_ne)
      let φ : X →L[ℝ] ℝ := (‖u‖⁻¹ : ℝ) • ψ
      have hφ_u : φ u = 1 := by
        simp [φ, hψ_u, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
      let πV : X → X := fun x => x - (φ x) • u
      have hπV_u : πV u = 0 := by simp [πV, hφ_u]
      have hπV_add : ∀ x y : X, πV (x + y) = πV x + πV y := fun x y => by
        simp only [πV, map_add, add_smul]; abel
      have hπV_smul : ∀ (c : ℝ) (x : X), πV (c • x) = c • πV x := fun c x => by
        simp only [πV, map_smul, smul_eq_mul, mul_smul, smul_sub]
      have hdecomp : ∀ x : X, (φ x) • u + πV x = x := fun x => by simp [πV]
      -- Find M > 0 such that ∀ x ∈ ⋃ B h, φ x > 0 → φ x ≤ M * ‖πV x‖
      have hM_exists : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ ⋃ h, B h, 0 < φ x → φ x ≤ M * ‖πV x‖ := by
        by_contra hno
        push Not at hno
        have hseq : ∀ n : ℕ, ∃ x ∈ ⋃ h, B h, 0 < φ x ∧ ((n : ℝ) + 1) * ‖πV x‖ < φ x := fun n =>
          hno ((n : ℝ) + 1) (by positivity)
        choose x hx_mem hx_pos hx_lt using hseq
        let y : ℕ → X := fun n => (φ (x n))⁻¹ • x n
        have hy_mem : ∀ n, y n ∈ ⋃ h, B h := fun n => by
          obtain ⟨h, hxh⟩ := Set.mem_iUnion.mp (hx_mem n)
          exact Set.mem_iUnion.mpr ⟨h, hB_cone h _ (inv_pos.mpr (hx_pos n)).le _ hxh⟩
        have hy_tendsto : Filter.Tendsto y Filter.atTop (nhds u) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
          refine ⟨N₀, fun n hn => ?_⟩
          rw [dist_eq_norm]
          have hsub : y n - u = (φ (x n))⁻¹ • πV (x n) := by
            simp only [y, πV, smul_sub, smul_smul, inv_mul_cancel₀ (hx_pos n).ne', one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos n))]
          have hlt1 : (φ (x n))⁻¹ * ‖πV (x n)‖ < 1 / ((n : ℝ) + 1) := by
            rw [inv_mul_eq_div, div_lt_div_iff₀ (hx_pos n) (by positivity)]
            linarith [hx_lt n]
          have hle2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          linarith
        have hU_closed : IsClosed (⋃ h, B h) := isClosed_iUnion_of_finite hB_closed
        exact hu_not (hU_closed.mem_of_tendsto hy_tendsto (Filter.Eventually.of_forall hy_mem))
      obtain ⟨M, hM_pos, hM_bound⟩ := hM_exists
      -- Construct the norm N(x) = |φ x| + M * ‖πV x‖
      let N : RealNorm X :=
        { toFun := fun x => |φ x| + M * ‖πV x‖
          map_add_le' := fun x y => by
            have h1 : |φ (x + y)| ≤ |φ x| + |φ y| := by rw [map_add]; exact abs_add_le _ _
            have h2 : ‖πV (x + y)‖ ≤ ‖πV x‖ + ‖πV y‖ := by rw [hπV_add]; exact norm_add_le _ _
            nlinarith
          map_smul' := fun c x => by
            simp only [map_smul, smul_eq_mul, abs_mul, hπV_smul, norm_smul, Real.norm_eq_abs]
            ring
          eq_zero_of_map_eq_zero' := fun x hx => by
            have h1 : 0 ≤ |φ x| := abs_nonneg _
            have h2 : 0 ≤ M * ‖πV x‖ := mul_nonneg hM_pos.le (norm_nonneg _)
            have hφ0 : φ x = 0 := abs_eq_zero.mp (by linarith)
            have hπ0 : πV x = 0 := by
              have : M * ‖πV x‖ = 0 := by linarith
              have : ‖πV x‖ = 0 := (mul_eq_zero.mp this).resolve_left hM_pos.ne'
              exact norm_eq_zero.mp this
            rw [← hdecomp x, hφ0, hπ0, zero_smul, add_zero] }
      let S : ι → Set (WithNorm N) := fun h => WithNorm.ofX N '' B h
      have hu_sph : WithNorm.ofX N u ∈ Metric.sphere (0 : WithNorm N) 1 := by
        change dist (WithNorm.ofX N u) 0 = 1
        rw [dist_zero_right, WithNorm.norm_eq]
        change |φ u| + M * ‖πV u‖ = 1
        simp [hφ_u, hπV_u]
      have hdist_ge : ∀ y ∈ ⋃ h, B h, 1 ≤ N (u - y) := by
        intro y hy
        change 1 ≤ |φ (u - y)| + M * ‖πV (u - y)‖
        have hφ_sub : φ (u - y) = 1 - φ y := by rw [map_sub, hφ_u]
        have hπ_sub : πV (u - y) = -πV y := by
          have : u - y = u + (-1 : ℝ) • y := by simp [sub_eq_add_neg]
          rw [this, hπV_add, hπV_u, zero_add, hπV_smul, neg_one_smul]
        rw [hφ_sub, hπ_sub, norm_neg]
        by_cases hy_pos : 0 < φ y
        · have hM := hM_bound y hy hy_pos
          have habs : 1 - φ y ≤ |1 - φ y| := le_abs_self _
          linarith
        · push Not at hy_pos
          have habs : 1 - φ y ≤ |1 - φ y| := le_abs_self _
          have hnonneg : 0 ≤ M * ‖πV y‖ := mul_nonneg hM_pos.le (norm_nonneg _)
          linarith
      have hK_comp : IsCompact (Metric.sphere (0 : WithNorm N) 1) := isCompact_sphere 0 1
      have hK_ne : (Metric.sphere (0 : WithNorm N) 1).Nonempty := ⟨WithNorm.ofX N u, hu_sph⟩
      have hU_ne : (⋃ h, S h).Nonempty := by
        obtain ⟨h₀⟩ := ‹Nonempty ι›
        exact ⟨WithNorm.ofX N 0, Set.mem_iUnion.mpr ⟨h₀, 0, hB_zero h₀, rfl⟩⟩
      have hWinf_ge : 1 ≤ WithNorm.W_inf_norm N B := by
        unfold WithNorm.W_inf_norm W_inf globalClosure
        refine le_trans ?_ (le_csSup (hK_comp.image (continuous_infDist_globalClosure S)).bddAbove
          ⟨WithNorm.ofX N u, hu_sph, rfl⟩)
        dsimp only
        rw [Metric.infDist_closure, Metric.le_infDist hU_ne]
        intro z hz
        obtain ⟨h, hzh⟩ := Set.mem_iUnion.mp hz
        obtain ⟨y, hyB, rfl⟩ := hzh
        rw [WithNorm.dist_eq]
        exact hdist_ge y (Set.mem_iUnion.mpr ⟨h, hyB⟩)
      have hW_le : WithNorm.W_norm N B j ≤ 1 := by
        obtain ⟨h₀⟩ := ‹Nonempty ι›
        unfold WithNorm.W_norm
        refine (W_le_menuErr S hK_comp hK_ne {h₀} (Finset.singleton_nonempty h₀) (by simpa using hj)).trans ?_
        rw [menuErr_le_iff S hK_ne {h₀} (Finset.singleton_nonempty h₀) 1 hK_comp]
        intro x hx
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S]
        have h0S : (0 : WithNorm N) ∈ S h₀ := ⟨0, hB_zero h₀, rfl⟩
        calc Metric.infDist x (S h₀) ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0S
          _ = 1 := by simpa [Metric.mem_sphere] using hx
      linarith [hall N]
    refine ⟨hcov, fun T hT hcard hTcov => ?_⟩
    let N₀ := RealNorm.ofNormedSpace X
    let S₀ : ι → Set (WithNorm N₀) := fun h => WithNorm.ofX N₀ '' B h
    have hK_comp : IsCompact (Metric.sphere (0 : WithNorm N₀) 1) := isCompact_sphere 0 1
    have hK_ne : (Metric.sphere (0 : WithNorm N₀) 1).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : WithNorm N₀)
      exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hW_le0 : WithNorm.W_norm N₀ B j ≤ 0 := by
      unfold WithNorm.W_norm
      refine (W_le_menuErr S₀ hK_comp hK_ne T hT hcard).trans ?_
      rw [menuErr_le_iff S₀ hK_ne T hT 0 hK_comp]
      intro x _
      have hx_mem : WithNorm.toX N₀ x ∈ ⋃ h ∈ T, B h := hTcov ▸ Set.mem_univ _
      obtain ⟨h, hhT, hxh⟩ := Set.mem_iUnion₂.mp hx_mem
      refine (Finset.inf'_le (f := fun h => strategyErr S₀ h x) hhT).trans ?_
      have hxS : x ∈ S₀ h := ⟨WithNorm.toX N₀ x, hxh, rfl⟩
      rw [strategyErr_eq_infDist_S, Metric.infDist_zero_of_mem hxS]
    have hWinf_nonneg : 0 ≤ WithNorm.W_inf_norm N₀ B := W_inf_nonneg S₀ hK_comp hK_ne
    linarith [hall N₀]
  · -- (2) → (1)
    rintro ⟨hcov, hnocov⟩ N
    let S : ι → Set (WithNorm N) := fun h => WithNorm.ofX N '' B h
    have hK_comp : IsCompact (Metric.sphere (0 : WithNorm N) 1) := isCompact_sphere 0 1
    have hK_ne : (Metric.sphere (0 : WithNorm N) 1).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : WithNorm N)
      exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hWinf0 : WithNorm.W_inf_norm N B = 0 := by
      unfold WithNorm.W_inf_norm
      apply le_antisymm _ (W_inf_nonneg S hK_comp hK_ne)
      apply csSup_le (hK_ne.image _)
      rintro _ ⟨x, -, rfl⟩
      dsimp only
      have hU : (⋃ h, S h) = Set.univ := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S]
        have : WithNorm.toX N z ∈ ⋃ h, B h := hcov ▸ Set.mem_univ _
        obtain ⟨h, hh⟩ := Set.mem_iUnion.mp this
        exact ⟨h, WithNorm.toX N z, hh, rfl⟩
      have hL : globalClosure S = Set.univ := by unfold globalClosure; rw [hU, closure_univ]
      rw [hL, Metric.infDist_zero_of_mem (Set.mem_univ x)]
    rw [hWinf0]
    by_contra hle
    push Not at hle
    rw [WithNorm.W_norm, W_le_iff_closed_nbhd_cover S hK_comp hK_ne hj 0] at hle
    obtain ⟨T, hT, hcard, hTcov⟩ := hle
    apply hnocov T hT hcard
    ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · obtain ⟨h, hhT⟩ := hT
      exact Set.mem_iUnion₂.mpr ⟨h, hhT, hx0 ▸ hB_zero h⟩
    · have hNx_pos : 0 < N x := N.pos_of_ne_zero hx0
      let u : WithNorm N := WithNorm.ofX N ((N x)⁻¹ • x)
      have hu_sph : u ∈ Metric.sphere (0 : WithNorm N) 1 := by
        change dist u 0 = 1
        rw [dist_zero_right, WithNorm.norm_eq]
        change N ((N x)⁻¹ • x) = 1
        rw [N.map_smul', abs_of_pos (inv_pos.mpr hNx_pos), inv_mul_cancel₀ hNx_pos.ne']
      obtain ⟨h, hhT, hdist0⟩ := Set.mem_iUnion₂.mp (hTcov hu_sph)
      have heq0 : Metric.infDist u (S h) = 0 := by
        have hdist0' : strategyErr S h u ≤ 0 := hdist0
        rw [strategyErr_eq_infDist_S] at hdist0'
        exact le_antisymm hdist0' Metric.infDist_nonneg
      have hS_closed : IsClosed (S h) := WithNorm.isClosed_image N (hB_closed h)
      have hu_mem : u ∈ S h := (hS_closed.mem_iff_infDist_zero ⟨0, 0, hB_zero h, rfl⟩).mpr heq0
      obtain ⟨y, hyB, hyu⟩ := hu_mem
      have hy_eq : y = (N x)⁻¹ • x := hyu
      have hmem_x : x ∈ B h := by
        have := hB_cone h (N x) hNx_pos.le _ (hy_eq ▸ hyB)
        rwa [smul_inv_smul₀ hNx_pos.ne'] at this
      exact Set.mem_iUnion₂.mpr ⟨h, hhT, hmem_x⟩

end Theorem3

section SmoothNormBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **§3 Boundary Theorem**: If `B_h` are finitely many closed centrally-symmetric cones
containing `0` in finite-dimensional `X ≠ 0` and the norm on `X` is differentiable off zero,
then `W_∞(B, S_1) < 1 ↔ span ℝ (⋃ h, B_h) = ⊤`. -/
theorem boundary_smooth_norm_iff_span [Nontrivial X] {ι : Type*} [Finite ι] [Nonempty ι]
    (B : ι → Set X)
    (hB_zero : ∀ h, (0 : X) ∈ B h)
    (hB_cone : ∀ h (t : ℝ), 0 ≤ t → ∀ x ∈ B h, t • x ∈ B h)
    (hB_symm : ∀ h (x : X), x ∈ B h → -x ∈ B h)
    (hsmooth : ∀ x : X, x ≠ 0 → DifferentiableAt ℝ (fun y : X => ‖y‖) x) :
    W_inf B (Metric.sphere (0 : X) 1) < 1 ↔ Submodule.span ℝ (⋃ h, B h) = ⊤ := by
  have hS_comp : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : X) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hU_ne : (⋃ h, B h).Nonempty := by
    obtain ⟨h₀⟩ := ‹Nonempty ι›
    exact ⟨0, Set.mem_iUnion.mpr ⟨h₀, hB_zero h₀⟩⟩
  constructor
  · -- (→) If span ≠ ⊤, construct unit-norm annihilator ψ₁ and unit x₀ with |ψ₁ x₀| = 1
    intro hlt
    by_contra hnot_top
    set Wsub : Submodule ℝ X := Submodule.span ℝ (⋃ h, B h)
    have hlt_top : Wsub < ⊤ := lt_top_iff_ne_top.mpr hnot_top
    obtain ⟨z, -, hz_not⟩ := exists_mem_notMem_of_lt hlt_top
    obtain ⟨ψ, hψ_zero, hψ_z⟩ : ∃ ψ : X →L[ℝ] ℝ, (∀ w ∈ Wsub, ψ w = 0) ∧ ψ z ≠ 0 := by
      obtain ⟨V, hV⟩ := Submodule.exists_isCompl Wsub
      let e := Submodule.prodEquivOfIsCompl Wsub V hV
      let pV : X →ₗ[ℝ] V := (LinearMap.snd ℝ Wsub V).comp e.symm.toLinearMap
      have hpVw : ∀ w ∈ Wsub, pV w = 0 := fun w hw => by
        have h1 : e (⟨w, hw⟩, 0) = w := by simp [e]
        have h2 : e.symm w = (⟨w, hw⟩, 0) := by
          conv_lhs => rw [← h1]
          exact e.symm_apply_apply (⟨w, hw⟩, 0)
        simp [pV, h2]
      have hpVz : pV z ≠ 0 := by
        intro h0
        have he := e.apply_symm_apply z
        have hpair : e.symm z = ((e.symm z).1, 0) := Prod.ext rfl h0
        rw [hpair] at he
        have hzW : z ∈ Wsub := by
          have : e ((e.symm z).1, 0) = ((e.symm z).1 : X) := by simp [e]
          rw [this] at he
          exact he ▸ (e.symm z).1.2
        exact hz_not hzW
      obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ ((pV z : V) : X) (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hpVz))
      let φ_lin : X →ₗ[ℝ] ℝ := (φ.toLinearMap.comp V.subtype).comp pV
      refine ⟨φ_lin.toContinuousLinearMap, fun w hw => ?_, ?_⟩
      · simp only [LinearMap.coe_toContinuousLinearMap', φ_lin, LinearMap.comp_apply, hpVw w hw,
          map_zero]
      · simp only [LinearMap.coe_toContinuousLinearMap', φ_lin, LinearMap.comp_apply]
        change φ (pV z : X) ≠ 0
        rw [hφ]
        exact norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hpVz)
    have hψ_ne : ψ ≠ 0 := fun h0 => hψ_z (by simp [h0])
    have hψ_norm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    let ψ₁ : X →L[ℝ] ℝ := ‖ψ‖⁻¹ • ψ
    have hψ₁_norm : ‖ψ₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hψ_norm_pos),
        inv_mul_cancel₀ hψ_norm_pos.ne']
    have hψ₁_zero : ∀ y ∈ ⋃ h, B h, ψ₁ y = 0 := fun y hy => by
      simp [ψ₁, hψ_zero y (Submodule.subset_span hy)]
    obtain ⟨x₀, hx₀S, hmax⟩ := hS_comp.exists_isMaxOn hS_ne (continuous_abs.comp ψ₁.continuous).continuousOn
    have hψ₁_x₀ : |ψ₁ x₀| = 1 := by
      apply le_antisymm
      · have hle := ψ₁.le_opNorm x₀
        rw [hψ₁_norm, one_mul, Real.norm_eq_abs] at hle
        have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀S
        linarith
      · by_contra hlt1
        push Not at hlt1
        have hle_op : ‖ψ₁‖ ≤ |ψ₁ x₀| := by
          apply ContinuousLinearMap.opNorm_le_bound ψ₁ (abs_nonneg _)
          intro x
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            have hx_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
              simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
            have hle : |ψ₁ (‖x‖⁻¹ • x)| ≤ |ψ₁ x₀| := hmax hx_sph
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)] at hle
            have hmul := mul_le_mul_of_nonneg_right hle hx_pos.le
            rw [Real.norm_eq_abs]
            calc |ψ₁ x| = ‖x‖⁻¹ * |ψ₁ x| * ‖x‖ := by field_simp [hx_pos.ne']
              _ ≤ |ψ₁ x₀| * ‖x‖ := hmul
        linarith
    have hdist_ge : 1 ≤ Metric.infDist x₀ (globalClosure B) := by
      unfold globalClosure
      rw [Metric.infDist_closure, Metric.le_infDist hU_ne]
      intro y hy
      rw [dist_eq_norm]
      have h1 : |ψ₁ (x₀ - y)| ≤ ‖ψ₁‖ * ‖x₀ - y‖ := by
        simpa [Real.norm_eq_abs] using ψ₁.le_opNorm (x₀ - y)
      rw [map_sub, hψ₁_zero y hy, sub_zero, hψ₁_x₀, hψ₁_norm, one_mul] at h1
      exact h1
    have hWinf_ge : 1 ≤ W_inf B (Metric.sphere (0 : X) 1) :=
      hdist_ge.trans (le_csSup (hS_comp.image (continuous_infDist_globalClosure B)).bddAbove
        ⟨x₀, hx₀S, rfl⟩)
    linarith
  · -- (←) If span = ⊤, use HasFDerivAt.isLittleO at the maximizer x₀ ∈ S_1
    intro hspan
    obtain ⟨x₀, hx₀S, hx₀_eq, -⟩ := exists_max_infDist_globalClosure B hS_comp hS_ne
    rw [← hx₀_eq]
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀S
    have hx₀_ne : x₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hx₀_norm; norm_num at hx₀_norm
    let D : X →L[ℝ] ℝ := fderiv ℝ (fun y : X => ‖y‖) x₀
    have hD_has : HasFDerivAt (fun y : X => ‖y‖) D x₀ := (hsmooth x₀ hx₀_ne).hasFDerivAt
    have hD_o := hD_has.isLittleO
    -- First show D x₀ = 1 using h = t • x₀ as t → 0⁺
    have hD_x₀ : D x₀ = 1 := by
      by_contra hne
      have hpos_diff : 0 < |1 - D x₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hbound := hD_o.bound (show (0 : ℝ) < |1 - D x₀| / 2 by positivity)
      rw [Metric.eventually_nhds_iff] at hbound
      obtain ⟨δ, hδ_pos, hδ⟩ := hbound
      let t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_ltδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hmem : dist (x₀ + t • x₀) x₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
          hx₀_norm, mul_one]
        exact ht_ltδ
      have hstep := hδ hmem
      rw [add_sub_cancel_left] at hstep
      have hnorm_sum : ‖x₀ + t • x₀‖ = 1 + t := by
        have : x₀ + t • x₀ = (1 + t) • x₀ := by rw [add_smul, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hx₀_norm, mul_one]
      simp only [hnorm_sum, hx₀_norm, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, mul_one] at hstep
      have hlhs : |1 + t - 1 - t * D x₀| = t * |1 - D x₀| := by
        have : 1 + t - 1 - t * D x₀ = t * (1 - D x₀) := by ring
        rw [this, abs_mul, abs_of_pos ht_pos]
      rw [hlhs] at hstep
      nlinarith
    -- Since span (⋃ B h) = ⊤ and D x₀ = 1 ≠ 0, there exists v ∈ ⋃ B h with D v > 0
    have hv_exists : ∃ v ∈ ⋃ h, B h, 0 < D v := by
      by_contra hno
      push Not at hno
      have hker : ∀ v ∈ ⋃ h, B h, D v = 0 := fun v hv => by
        have hle1 : D v ≤ 0 := hno v hv
        have hv_neg : -v ∈ ⋃ h, B h := by
          obtain ⟨h, hvh⟩ := Set.mem_iUnion.mp hv
          exact Set.mem_iUnion.mpr ⟨h, hB_symm h v hvh⟩
        have hle2 : D (-v) ≤ 0 := hno (-v) hv_neg
        rw [map_neg] at hle2
        linarith
      have hsub : Submodule.span ℝ (⋃ h, B h) ≤ LinearMap.ker D.toLinearMap :=
        Submodule.span_le.mpr (fun v hv => hker v hv)
      rw [hspan] at hsub
      have : D x₀ = 0 := hsub (Submodule.mem_top (x := x₀))
      linarith
    obtain ⟨v, hvU, hDv_pos⟩ := hv_exists
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, map_zero] at hDv_pos; exact lt_irrefl 0 hDv_pos
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    -- Use hD_o with c = D v / (2 * ‖v‖) > 0 and h = (-t) • v for small t > 0
    have hc_pos : 0 < D v / (2 * ‖v‖) := div_pos hDv_pos (by positivity)
    have hbound := hD_o.bound hc_pos
    rw [Metric.eventually_nhds_iff] at hbound
    obtain ⟨δ, hδ_pos, hδ⟩ := hbound
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    have hmem : dist (x₀ - t • v) x₀ < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      have : t * ‖v‖ = δ / 2 := by simp [t]; field_simp [hv_norm_pos.ne']
      linarith
    have hstep := hδ hmem
    have hsub_eq : x₀ - t • v - x₀ = (-t) • v := by simp [neg_smul]
    rw [hsub_eq, hx₀_norm, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos] at hstep
    have hlt1 : ‖x₀ - t • v‖ < 1 := by
      have h1 : ‖x₀ - t • v‖ - 1 - (-t * D v) ≤ D v / (2 * ‖v‖) * (t * ‖v‖) :=
        (abs_le.mp hstep).2
      have h2 : D v / (2 * ‖v‖) * (t * ‖v‖) = t * D v / 2 := by
        field_simp [hv_norm_pos.ne']
      rw [h2] at h1
      have hprod : 0 < t * D v := mul_pos ht_pos hDv_pos
      linarith
    have htv_mem : t • v ∈ globalClosure B := by
      obtain ⟨h, hvh⟩ := Set.mem_iUnion.mp hvU
      exact subset_closure (Set.mem_iUnion.mpr ⟨h, hB_cone h t ht_pos.le v hvh⟩)
    calc Metric.infDist x₀ (globalClosure B)
        ≤ dist x₀ (t • v) := Metric.infDist_le_dist_of_mem htv_mem
      _ = ‖x₀ - t • v‖ := dist_eq_norm x₀ (t • v)
      _ < 1 := hlt1

/-- §3 Smooth-norm strict advantage corollary: if `⋃ h, B_h` spans `X` and no `j` members
span `X`, then for every norm differentiable off zero, `W_∞ < 1 = W_j`. -/
theorem smooth_norm_strict_advantage_of_span [Nontrivial X] {ι : Type*} [Finite ι] [Nonempty ι]
    (B : ι → Set X)
    (hB_zero : ∀ h, (0 : X) ∈ B h)
    (hB_cone : ∀ h (t : ℝ), 0 ≤ t → ∀ x ∈ B h, t • x ∈ B h)
    (hB_symm : ∀ h (x : X), x ∈ B h → -x ∈ B h)
    (hsmooth : ∀ x : X, x ≠ 0 → DifferentiableAt ℝ (fun y : X => ‖y‖) x)
    {j : ℕ} (hj : 1 ≤ j)
    (hspan : Submodule.span ℝ (⋃ h, B h) = ⊤)
    (hnospan : ∀ T : Finset ι, T.Nonempty → T.card ≤ j →
      Submodule.span ℝ (⋃ h ∈ T, B h) ≠ ⊤) :
    W_inf B (Metric.sphere (0 : X) 1) < 1 ∧ W B (Metric.sphere (0 : X) 1) j = 1 := by
  have hS_comp : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : X) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hWinf_lt : W_inf B (Metric.sphere (0 : X) 1) < 1 :=
    (boundary_smooth_norm_iff_span B hB_zero hB_cone hB_symm hsmooth).mpr hspan
  refine ⟨hWinf_lt, ?_⟩
  apply le_antisymm
  · obtain ⟨h₀⟩ := ‹Nonempty ι›
    refine (W_le_menuErr B hS_comp hS_ne {h₀} (Finset.singleton_nonempty h₀) (by simpa using hj)).trans ?_
    rw [menuErr_le_iff B hS_ne {h₀} (Finset.singleton_nonempty h₀) 1 hS_comp]
    intro x hx
    simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S]
    calc Metric.infDist x (B h₀) ≤ dist x 0 := Metric.infDist_le_dist_of_mem (hB_zero h₀)
      _ = 1 := by simpa [Metric.mem_sphere] using hx
  · apply le_csInf (W_set_nonempty B _ hj)
    rintro r ⟨T, hT, hcard, rfl⟩
    have : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
    let BT : T → Set X := fun h => B h.1
    have hBT_span : Submodule.span ℝ (⋃ h : T, BT h) ≠ ⊤ := by
      have heq : (⋃ h : T, BT h) = ⋃ h ∈ T, B h := by ext x; simp [BT]
      rw [heq]
      exact hnospan T hT hcard
    have hWinf_T_ge : 1 ≤ W_inf BT (Metric.sphere (0 : X) 1) := by
      by_contra hlt
      push Not at hlt
      exact hBT_span ((boundary_smooth_norm_iff_span BT
        (fun h => hB_zero h.1)
        (fun h => hB_cone h.1) (fun h => hB_symm h.1) hsmooth).mp hlt)
    refine hWinf_T_ge.trans ?_
    apply csSup_le (hS_ne.image _)
    rintro _ ⟨x, hxS, rfl⟩
    dsimp only
    refine le_trans ?_ (menuPointErr_le_menuErr B hS_comp T hT hxS)
    unfold menuPointErr
    apply Finset.le_inf' hT
    intro h hhT
    unfold strategyErr globalClosure closedAttainable
    rw [Metric.infDist_closure, Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset
      (Set.subset_iUnion BT ⟨h, hhT⟩) ⟨0, hB_zero h⟩

end SmoothNormBoundary

end StructureCompetition
