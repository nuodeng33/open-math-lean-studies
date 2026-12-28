module

public import StructureCompetition.FiniteCover
public import StructureCompetition.OpenLocus
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbation Stability, Radius-2 Cone Truncation, and Cubic Perturbation Counterexample

Formalizes the perturbation results in §3 of `StructureCompetition/INTRINSIC.md`:
- Uniform distance-function / Hausdorff perturbation stability:
  `|W_j(S₁, K₁) - W_j(S₂, K₂)| ≤ η + δ`,
  `|W_∞(S₁, K₁) - W_∞(S₂, K₂)| ≤ η + δ`,
  and `|Γ(S₁, K₁) - Γ(S₂, K₂)| ≤ 2 (η + δ)`.
- Radius-2 cone truncation: for any set `B` containing `0` and any unit vector `x` (`‖x‖ = 1`),
  `infDist x B = infDist x (B ∩ closedBall 0 2)`.
- Cubic perturbation counterexample: for `f_a(t) = t^3 - a t` on `P = X = ℝ` tested on
  `K = {-1, 1}`:
  - at `a = 0`, `O_{f_0} = R_{f_0} = ℝ` and `W_1 = W_∞ = Γ = 0`;
  - for `0 < a < 1`, with `r = √(a / 3)` and `b = 2 r^3`,
    `O_{f_a} = R_{f_a} = {-r, r}ᶜ`, the three open intervals `(-∞, -r)`, `(-r, r)`, `(r, ∞)`
    have closed images `(-∞, b]`, `[-b, b]`, `[-b, ∞)`, `W_∞ = 0`, and `W_1 = Γ = 1 - b`.
-/

@[expose] public section

namespace StructureCompetition

section PerturbationStability

variable {X : Type*} [PseudoMetricSpace X]

lemma W_perturbation_one_way {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (A : ι₁ → Set X) (B : ι₂ → Set X) {KA KB : Set X}
    (hKA : IsCompact KA)
    (hKB : IsCompact KB) (hKBne : KB.Nonempty)
    {η δ : ℝ}
    (hKBA : ∀ y ∈ KB, ∃ x ∈ KA, dist y x ≤ δ)
    (hAB : ∀ a : ι₁, ∃ b : ι₂, ∀ y ∈ KB, strategyErr B b y ≤ strategyErr A a y + η)
    {j : ℕ} (hj : 1 ≤ j) :
    W B KB j ≤ W A KA j + (η + δ) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (W_set_nonempty A KA hj)
  rintro r ⟨T, hT, hcard, rfl⟩
  rw [sub_le_iff_le_add]
  classical
  choose g hg using hAB
  let T' : Finset ι₂ := T.image g
  have hT' : T'.Nonempty := hT.image g
  have hcard' : T'.card ≤ j := Finset.card_image_le.trans hcard
  refine (W_le_menuErr B hKB hKBne T' hT' hcard').trans ?_
  rw [menuErr_le_iff B hKBne T' hT' _ hKB]
  intro y hyKB
  obtain ⟨x, hxKA, hdist⟩ := hKBA y hyKB
  obtain ⟨a, haT, haeq⟩ := Finset.exists_mem_eq_inf' hT (fun a => strategyErr A a x)
  have h1 : menuPointErr B T' hT' y ≤ strategyErr B (g a) y :=
    Finset.inf'_le (f := fun b => strategyErr B b y) (Finset.mem_image_of_mem g haT)
  have h2 : strategyErr B (g a) y ≤ strategyErr A a y + η := hg a y hyKB
  have h3 : strategyErr A a y ≤ strategyErr A a x + dist y x := by
    have := (lipschitzWith_strategyErr A a).dist_le_mul y x
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [(abs_le.mp this).2]
  have h4 : strategyErr A a x ≤ menuErr A KA T hT := by
    have : menuPointErr A T hT x = strategyErr A a x := haeq
    rw [← this]
    exact menuPointErr_le_menuErr A hKA T hT hxKA
  linarith

/-- Perturbation stability (§3): matching closed outputs to uniform distance-function error `η`
and test sets to Hausdorff distance `δ` changes every `W_j` by at most `η + δ`. -/
theorem W_perturbation_bound {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (S₁ : ι₁ → Set X) (S₂ : ι₂ → Set X) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    {η δ : ℝ}
    (hK12 : ∀ x ∈ K₁, ∃ y ∈ K₂, dist x y ≤ δ)
    (hK21 : ∀ y ∈ K₂, ∃ x ∈ K₁, dist y x ≤ δ)
    (hS12 : ∀ h₁ : ι₁, ∃ h₂ : ι₂, ∀ x ∈ K₂, strategyErr S₂ h₂ x ≤ strategyErr S₁ h₁ x + η)
    (hS21 : ∀ h₂ : ι₂, ∃ h₁ : ι₁, ∀ x ∈ K₁, strategyErr S₁ h₁ x ≤ strategyErr S₂ h₂ x + η) :
    ∀ j ≥ 1, |W S₁ K₁ j - W S₂ K₂ j| ≤ η + δ := by
  intro j hj
  rw [abs_le]
  constructor
  · have := W_perturbation_one_way S₁ S₂ hK₁ hK₂ hK₂ne hK21 hS12 hj
    linarith
  · have := W_perturbation_one_way S₂ S₁ hK₂ hK₁ hK₁ne hK12 hS21 hj
    linarith

/-- Adaptive error perturbation bound: `|W_∞(S₁, K₁) - W_∞(S₂, K₂)| ≤ η + δ`. -/
theorem W_inf_perturbation_bound {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (S₁ : ι₁ → Set X) (S₂ : ι₂ → Set X) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hS₁ : ∀ h, (S₁ h).Nonempty) (hS₂ : ∀ h, (S₂ h).Nonempty)
    {η δ : ℝ}
    (hK12 : ∀ x ∈ K₁, ∃ y ∈ K₂, dist x y ≤ δ)
    (hK21 : ∀ y ∈ K₂, ∃ x ∈ K₁, dist y x ≤ δ)
    (hS12 : ∀ h₁ : ι₁, ∃ h₂ : ι₂, ∀ x ∈ K₂, strategyErr S₂ h₂ x ≤ strategyErr S₁ h₁ x + η)
    (hS21 : ∀ h₂ : ι₂, ∃ h₁ : ι₁, ∀ x ∈ K₁, strategyErr S₁ h₁ x ≤ strategyErr S₂ h₂ x + η) :
    |W_inf S₁ K₁ - W_inf S₂ K₂| ≤ η + δ := by
  have h1 := tendsto_W_atTop S₁ hK₁ hK₁ne hS₁
  have h2 := tendsto_W_atTop S₂ hK₂ hK₂ne hS₂
  have hsub : Filter.Tendsto (fun j => |W S₁ K₁ j - W S₂ K₂ j|) Filter.atTop
      (nhds |W_inf S₁ K₁ - W_inf S₂ K₂|) :=
    (h1.sub h2).abs
  have hev : ∀ᶠ j in Filter.atTop, |W S₁ K₁ j - W S₂ K₂ j| ≤ η + δ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    exact W_perturbation_bound S₁ S₂ hK₁ hK₁ne hK₂ hK₂ne hK12 hK21 hS12 hS21 j hj
  exact le_of_tendsto hsub hev

/-- Gap perturbation bound (§3): `|Γ(S₁, K₁) - Γ(S₂, K₂)| ≤ 2 (η + δ)`. -/
theorem Gamma_perturbation_bound {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (S₁ : ι₁ → Set X) (S₂ : ι₂ → Set X) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hS₁ : ∀ h, (S₁ h).Nonempty) (hS₂ : ∀ h, (S₂ h).Nonempty)
    {η δ : ℝ}
    (hK12 : ∀ x ∈ K₁, ∃ y ∈ K₂, dist x y ≤ δ)
    (hK21 : ∀ y ∈ K₂, ∃ x ∈ K₁, dist y x ≤ δ)
    (hS12 : ∀ h₁ : ι₁, ∃ h₂ : ι₂, ∀ x ∈ K₂, strategyErr S₂ h₂ x ≤ strategyErr S₁ h₁ x + η)
    (hS21 : ∀ h₂ : ι₂, ∃ h₁ : ι₁, ∀ x ∈ K₁, strategyErr S₁ h₁ x ≤ strategyErr S₂ h₂ x + η) :
    |Gamma S₁ K₁ - Gamma S₂ K₂| ≤ 2 * (η + δ) := by
  have h1 := W_perturbation_bound S₁ S₂ hK₁ hK₁ne hK₂ hK₂ne hK12 hK21 hS12 hS21 1 le_rfl
  have hinf := W_inf_perturbation_bound S₁ S₂ hK₁ hK₁ne hK₂ hK₂ne hS₁ hS₂ hK12 hK21 hS12 hS21
  unfold Gamma E_fixed
  have heq : W S₁ K₁ 1 - W_inf S₁ K₁ - (W S₂ K₂ 1 - W_inf S₂ K₂) =
      (W S₁ K₁ 1 - W S₂ K₂ 1) - (W_inf S₁ K₁ - W_inf S₂ K₂) := by ring
  rw [heq]
  calc |(W S₁ K₁ 1 - W S₂ K₂ 1) - (W_inf S₁ K₁ - W_inf S₂ K₂)|
      ≤ |W S₁ K₁ 1 - W S₂ K₂ 1| + |W_inf S₁ K₁ - W_inf S₂ K₂| := abs_sub _ _
    _ ≤ (η + δ) + (η + δ) := add_le_add h1 hinf
    _ = 2 * (η + δ) := by ring

end PerturbationStability

section RadiusTwoTruncation

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Radius-2 truncation (§3): for any set `B` containing `0` and any unit vector `x` (`‖x‖ = 1`),
truncating `B` to the closed ball of radius `2` does not change `infDist x B`, because any
approximant better than `0` lies in `closedBall 0 2`. -/
theorem infDist_eq_inter_closedBall_two {B : Set X} (h0 : (0 : X) ∈ B) {x : X} (hx : ‖x‖ = 1) :
    Metric.infDist x B = Metric.infDist x (B ∩ Metric.closedBall (0 : X) 2) := by
  have h0_mem : (0 : X) ∈ B ∩ Metric.closedBall (0 : X) 2 :=
    ⟨h0, by simp [Metric.mem_closedBall]⟩
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset Set.inter_subset_left ⟨0, h0_mem⟩
  · rw [Metric.le_infDist ⟨0, h0⟩]
    intro y hyB
    by_cases hy2 : ‖y‖ ≤ 2
    · exact Metric.infDist_le_dist_of_mem ⟨hyB, by simpa [Metric.mem_closedBall] using hy2⟩
    · push Not at hy2
      have h1 : Metric.infDist x (B ∩ Metric.closedBall (0 : X) 2) ≤ 1 := by
        calc Metric.infDist x (B ∩ Metric.closedBall (0 : X) 2)
            ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0_mem
          _ = ‖x‖ := dist_zero_right x
          _ = 1 := hx
      have h2 : 1 ≤ dist x y := by
        rw [dist_eq_norm]
        have htri := norm_sub_norm_le y x
        rw [norm_sub_rev] at htri
        linarith
      exact h1.trans h2

end RadiusTwoTruncation

section CubicPerturbationCounterexample

/-- Helper: `f_a(t) = t^3 - a * t` is surjective onto `ℝ` for every `a : ℝ`. -/
lemma cubic_surjective (a : ℝ) : Function.Surjective (fun t : ℝ => t ^ 3 - a * t) := by
  intro y
  have hcont : Continuous (fun t : ℝ => t ^ 3 - a * t) := by fun_prop
  -- Choose M large enough that f_a(-M) ≤ y ≤ f_a(M)
  let M : ℝ := max 1 (|a| + |y| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : |a| + |y| + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hhi : y ≤ M ^ 3 - a * M := by
    have hM2_ge : M ^ 2 ≥ M := by nlinarith
    have haM : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) hM_pos.le
    have hyM : y ≤ |y| * M := by
      calc y ≤ |y| := le_abs_self y
        _ = |y| * 1 := (mul_one _).symm
        _ ≤ |y| * M := mul_le_mul_of_nonneg_left hM1 (abs_nonneg y)
    have hcube : M ^ 3 ≥ (|a| + |y| + 1) * M := by
      calc M ^ 3 = M * M * M := by ring
        _ ≥ M * 1 * M := by nlinarith
        _ = M * M := by ring
        _ ≥ (|a| + |y| + 1) * M := by nlinarith
    linarith
  have hlo : (-M) ^ 3 - a * (-M) ≤ y := by
    have haM : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) hM_pos.le
    have hyM : -y ≤ |y| * M := by
      calc -y ≤ |y| := neg_le_abs y
        _ = |y| * 1 := (mul_one _).symm
        _ ≤ |y| * M := mul_le_mul_of_nonneg_left hM1 (abs_nonneg y)
    have hcube : M ^ 3 ≥ (|a| + |y| + 1) * M := by
      calc M ^ 3 = M * M * M := by ring
        _ ≥ M * 1 * M := by nlinarith
        _ = M * M := by ring
        _ ≥ (|a| + |y| + 1) * M := by nlinarith
    have hneg : (-M) ^ 3 - a * (-M) = -(M ^ 3) + a * M := by ring
    linarith
  have hmem : y ∈ Set.Icc ((-M) ^ 3 - a * (-M)) (M ^ 3 - a * M) := ⟨hlo, hhi⟩
  have hivt := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  obtain ⟨t, -, ht⟩ := hivt
  exact ⟨t, ht⟩

/-- Helper: at `a = 0`, `f_0(t) = t^3` is open everywhere, so `O_{f_0} = R_{f_0} = ℝ`. -/
lemma cubic_zero_robustLocus :
    let f₀ : ℝ → ℝ := fun t => t ^ 3
    openLocus f₀ = Set.univ ∧ robustLocus f₀ = Set.univ := by
  intro f₀
  have hrange : closure (Set.range f₀) = Set.univ := by
    have hsurj : Function.Surjective f₀ := by
      simpa [f₀] using cubic_surjective 0
    rw [hsurj.range_eq, closure_univ]
  have hmono : StrictMono f₀ := Odd.strictMono_pow (by decide : Odd 3)
  have hcont : Continuous f₀ := by fun_prop
  have hopen : openLocus f₀ = Set.univ := by
    ext t
    simp only [openLocus, Set.mem_ofPred_eq, IsOpenAtInTarget, hrange, nhdsWithin_univ,
      Set.mem_univ, iff_true]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Set.Ioo (t - ε) (t + ε) ⊆ U := fun s hs => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have him_sub : Set.Ioo (f₀ (t - ε)) (f₀ (t + ε)) ⊆ f₀ '' U := by
      intro y hy
      have hle : t - ε ≤ t + ε := by linarith
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo hle hcont.continuousOn hy
      exact ⟨s, hsub hs, hfs⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds (hmono (by linarith)) (hmono (by linarith))) him_sub
  exact ⟨hopen, by unfold robustLocus; rw [hopen, interior_univ]⟩

/-- Cubic perturbation counterexample (§3 of `INTRINSIC.md`):
For `f_a(t) = t^3 - a t` on `P = X = ℝ` with `0 < a < 1`, let `r = √(a / 3)` and `b = 2 r^3`.
Then:
1. `O_{f_a} = R_{f_a} = {-r, r}ᶜ` (the two strict turning points `±r` leave three open intervals).
2. The closed images of the three open intervals `(-∞, -r)`, `(-r, r)`, `(r, ∞)` are
   `(-∞, b]`, `[-b, b]`, `[-b, ∞)`.
3. On `K = {-1, 1}`, `W_∞ = 0` and `W_1 = Γ = 1 - b` (whereas at `a = 0`, `R_{f_0} = ℝ` and `W_1 = Γ = 0`). -/
theorem cubic_perturbation_counterexample {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let f : ℝ → ℝ := fun t => t ^ 3 - a * t
    let r : ℝ := Real.sqrt (a / 3)
    let b : ℝ := 2 * r ^ 3
    let I₁ : Set ℝ := Set.Iio (-r)
    let I₂ : Set ℝ := Set.Ioo (-r) r
    let I₃ : Set ℝ := Set.Ioi r
    let K : Set ℝ := {-1, 1}
    let S : Fin 3 → Set ℝ := ![f '' I₁, f '' I₂, f '' I₃]
    openLocus f = ({-r, r} : Set ℝ)ᶜ ∧
    robustLocus f = ({-r, r} : Set ℝ)ᶜ ∧
    closure (f '' I₁) = Set.Iic b ∧
    closure (f '' I₂) = Set.Icc (-b) b ∧
    closure (f '' I₃) = Set.Ici (-b) ∧
    W_inf S K = 0 ∧
    W S K 1 = 1 - b ∧
    Gamma S K = 1 - b := by
  intro f r b I₁ I₂ I₃ K S
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = a / 3 := Real.sq_sqrt (by linarith)
  have ha_eq : a = 3 * r ^ 2 := by linarith
  have hcont : Continuous f := by fun_prop
  have hrange : closure (Set.range f) = Set.univ := by
    rw [(cubic_surjective a).range_eq, closure_univ]
  have hf_neg_r : f (-r) = b := by
    simp only [f, b]; rw [ha_eq]; ring
  have hf_pos_r : f r = -b := by
    simp only [f, b]; rw [ha_eq]; ring
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < 1 := by
    have hr_sq_lt : r ^ 2 < 1 / 3 := by linarith
    have hr_lt1 : r < 1 := by nlinarith
    have hr_cube_lt : r ^ 3 < 1 / 3 := by nlinarith
    simp only [b]; linarith
  -- Strict monotonicity on each of the three open intervals
  have hmono1 : StrictMonoOn f I₁ := by
    intro x hx y hy hxy
    have hx' : x < -r := hx
    have hy' : y < -r := hy
    have hdiff : f y - f x = (y - x) * (y ^ 2 + y * x + x ^ 2 - 3 * r ^ 2) := by
      simp only [f]; rw [ha_eq]; ring
    have hpos : 0 < y ^ 2 + y * x + x ^ 2 - 3 * r ^ 2 := by nlinarith
    have : 0 < f y - f x := hdiff ▸ mul_pos (sub_pos.mpr hxy) hpos
    linarith
  have hanti2 : StrictAntiOn f I₂ := by
    intro x hx y hy hxy
    have hx1 : -r < x := hx.1
    have hx2 : x < r := hx.2
    have hy1 : -r < y := hy.1
    have hy2 : y < r := hy.2
    have hdiff : f x - f y = (y - x) * (3 * r ^ 2 - (y ^ 2 + y * x + x ^ 2)) := by
      simp only [f]; rw [ha_eq]; ring
    have hpos : 0 < 3 * r ^ 2 - (y ^ 2 + y * x + x ^ 2) := by
      have h1 : x ^ 2 < r ^ 2 := by nlinarith
      have h2 : y ^ 2 < r ^ 2 := by nlinarith
      have h3 : y * x ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
      nlinarith
    have : 0 < f x - f y := hdiff ▸ mul_pos (sub_pos.mpr hxy) hpos
    linarith
  have hmono3 : StrictMonoOn f I₃ := by
    intro x hx y hy hxy
    have hx' : r < x := hx
    have hy' : r < y := hy
    have hdiff : f y - f x = (y - x) * (y ^ 2 + y * x + x ^ 2 - 3 * r ^ 2) := by
      simp only [f]; rw [ha_eq]; ring
    have hpos : 0 < y ^ 2 + y * x + x ^ 2 - 3 * r ^ 2 := by nlinarith
    have : 0 < f y - f x := hdiff ▸ mul_pos (sub_pos.mpr hxy) hpos
    linarith
  -- Step 1: openLocus f = {-r, r}ᶜ
  have hopen : openLocus f = ({-r, r} : Set ℝ)ᶜ := by
    ext t
    simp only [openLocus, Set.mem_ofPred_eq, IsOpenAtInTarget, hrange, nhdsWithin_univ,
      Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro h
      constructor
      · rintro rfl
        have hnbhd := h (Set.Ioo (-2 * r) (2 * r)) (Ioo_mem_nhds (by linarith) (by linarith))
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
        have hmem : b + ε / 2 ∈ f '' Set.Ioo (-2 * r) (2 * r) := by
          apply hball
          rw [Metric.mem_ball, hf_neg_r, Real.dist_eq]
          simp only [add_sub_cancel_left, abs_of_pos (half_pos hε)]
          linarith
        obtain ⟨s, hs, hfs⟩ := hmem
        have hfac : f s - b = (s + r) ^ 2 * (s - 2 * r) := by
          simp only [f, b]; rw [ha_eq]; ring
        have hle0 : f s - b ≤ 0 := by
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hs.2])
        linarith
      · rintro rfl
        have hnbhd := h (Set.Ioo (-2 * r) (2 * r)) (Ioo_mem_nhds (by linarith) (by linarith))
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
        have hmem : -b - ε / 2 ∈ f '' Set.Ioo (-2 * r) (2 * r) := by
          apply hball
          rw [Metric.mem_ball, hf_pos_r, Real.dist_eq]
          have : -b - ε / 2 - -b = -(ε / 2) := by ring
          rw [this, abs_neg, abs_of_pos (half_pos hε)]
          linarith
        obtain ⟨s, hs, hfs⟩ := hmem
        have hfac : f s + b = (s - r) ^ 2 * (s + 2 * r) := by
          simp only [f, b]; rw [ha_eq]; ring
        have hge0 : 0 ≤ f s + b := by
          rw [hfac]
          exact mul_nonneg (sq_nonneg _) (by linarith [hs.1])
        linarith
    · rintro ⟨hne1, hne2⟩ U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      rcases lt_or_gt_of_ne hne1 with ht1 | ht1
      · -- t < -r: strictly increasing on (t - δ, t + δ) ⊆ I₁ ∩ U
        let δ : ℝ := min ε ((-r - t) / 2)
        have hδ : 0 < δ := lt_min hε (by linarith)
        have hsubU : Set.Ioo (t - δ) (t + δ) ⊆ U := fun s hs =>
          hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left ε ((-r - t) / 2)])
        have hlo_I1 : t - δ ∈ I₁ := by show t - δ < -r; linarith
        have hhi_I1 : t + δ ∈ I₁ := by
          show t + δ < -r; linarith [min_le_right ε ((-r - t) / 2)]
        have him : Set.Ioo (f (t - δ)) (f (t + δ)) ⊆ f '' U := fun y hy => by
          obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo (by linarith : t - δ ≤ t + δ) hcont.continuousOn hy
          exact ⟨s, hsubU hs, hfs⟩
        exact Filter.mem_of_superset
          (Ioo_mem_nhds (hmono1 hlo_I1 ht1 (by linarith)) (hmono1 ht1 hhi_I1 (by linarith))) him
      · rcases lt_or_gt_of_ne hne2 with ht2 | ht2
        · -- -r < t < r: strictly decreasing on (t - δ, t + δ) ⊆ I₂ ∩ U
          let δ : ℝ := min ε (min ((t - (-r)) / 2) ((r - t) / 2))
          have hδ : 0 < δ := lt_min hε (lt_min (by linarith) (by linarith))
          have hδ_le_ε : δ ≤ ε := min_le_left _ _
          have hδ_le_1 : δ ≤ (t - (-r)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          have hδ_le_2 : δ ≤ (r - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have hsubU : Set.Ioo (t - δ) (t + δ) ⊆ U := fun s hs =>
            hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
          have hlo_I2 : t - δ ∈ I₂ := ⟨by linarith, by linarith⟩
          have hhi_I2 : t + δ ∈ I₂ := ⟨by linarith, by linarith⟩
          have ht_I2 : t ∈ I₂ := ⟨ht1, ht2⟩
          have him : Set.Ioo (f (t + δ)) (f (t - δ)) ⊆ f '' U := fun y hy => by
            obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo' (by linarith : t - δ ≤ t + δ) hcont.continuousOn hy
            exact ⟨s, hsubU hs, hfs⟩
          exact Filter.mem_of_superset
            (Ioo_mem_nhds (hanti2 ht_I2 hhi_I2 (by linarith)) (hanti2 hlo_I2 ht_I2 (by linarith))) him
        · -- r < t: strictly increasing on (t - δ, t + δ) ⊆ I₃ ∩ U
          let δ : ℝ := min ε ((t - r) / 2)
          have hδ : 0 < δ := lt_min hε (by linarith)
          have hsubU : Set.Ioo (t - δ) (t + δ) ⊆ U := fun s hs =>
            hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left ε ((t - r) / 2)])
          have hlo_I3 : t - δ ∈ I₃ := by
            show r < t - δ; linarith [min_le_right ε ((t - r) / 2)]
          have hhi_I3 : t + δ ∈ I₃ := by show r < t + δ; linarith
          have him : Set.Ioo (f (t - δ)) (f (t + δ)) ⊆ f '' U := fun y hy => by
            obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo (by linarith : t - δ ≤ t + δ) hcont.continuousOn hy
            exact ⟨s, hsubU hs, hfs⟩
          exact Filter.mem_of_superset
            (Ioo_mem_nhds (hmono3 hlo_I3 ht2 (by linarith)) (hmono3 ht2 hhi_I3 (by linarith))) him
  have hrobust : robustLocus f = ({-r, r} : Set ℝ)ᶜ := by
    unfold robustLocus
    rw [hopen]
    have hfin : ({-r, r} : Set ℝ).Finite := (Set.finite_singleton r).insert (-r)
    exact hfin.isClosed.isOpen_compl.interior_eq
  -- Step 2: Closed images of I₁, I₂, I₃
  have hcl1 : closure (f '' I₁) = Set.Iic b := by
    have him : f '' I₁ = Set.Iio b := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        show f s < b
        have hfac : f s - b = (s + r) ^ 2 * (s - 2 * r) := by simp only [f, b]; rw [ha_eq]; ring
        have hs' : s < -r := hs
        have hneg : (s + r) ^ 2 * (s - 2 * r) < 0 :=
          mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (by linarith)
        linarith
      · intro hy
        show y ∈ f '' I₁
        -- Pick M > r large enough that f(-M) < y < f(-r) = b
        let M : ℝ := max (r + 1) (|a| + |y| + 1)
        have hM1 : r + 1 ≤ M := le_max_left _ _
        have hM2 : |a| + |y| + 1 ≤ M := le_max_right _ _
        have hM_ge1 : 1 ≤ M := by linarith
        have hM_pos : 0 < M := by linarith
        have hlo : f (-M) < y := by
          have haM : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) hM_pos.le
          have hyM : -y ≤ |y| * M := by
            calc -y ≤ |y| := neg_le_abs y
              _ = |y| * 1 := (mul_one _).symm
              _ ≤ |y| * M := mul_le_mul_of_nonneg_left hM_ge1 (abs_nonneg y)
          have hcube : M ^ 3 ≥ (|a| + |y| + 1) * M := by
            calc M ^ 3 = M * M * M := by ring
              _ ≥ M * 1 * M := by nlinarith
              _ = M * M := by ring
              _ ≥ (|a| + |y| + 1) * M := by nlinarith
          have hneg : f (-M) = -(M ^ 3) + a * M := by simp only [f]; ring
          linarith
        have hy_mem : y ∈ Set.Ioo (f (-M)) (f (-r)) := ⟨hlo, hf_neg_r ▸ hy⟩
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo (by linarith : -M ≤ -r) hcont.continuousOn hy_mem
        exact ⟨s, hs.2, hfs⟩
    rw [him, closure_Iio b]
  have hcl2 : closure (f '' I₂) = Set.Icc (-b) b := by
    have him : f '' I₂ = Set.Ioo (-b) b := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        have h1 : f s - b = (s + r) ^ 2 * (s - 2 * r) := by simp only [f, b]; rw [ha_eq]; ring
        have h2 : f s + b = (s - r) ^ 2 * (s + 2 * r) := by simp only [f, b]; rw [ha_eq]; ring
        constructor
        · have : 0 < (s - r) ^ 2 * (s + 2 * r) :=
            mul_pos (sq_pos_of_ne_zero (by linarith [hs.2])) (by linarith [hs.1])
          linarith
        · have : (s + r) ^ 2 * (s - 2 * r) < 0 :=
            mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith [hs.1])) (by linarith [hs.2])
          linarith
      · intro hy
        have hy_mem : y ∈ Set.Ioo (f r) (f (-r)) := by rw [hf_pos_r, hf_neg_r]; exact hy
        exact intermediate_value_Ioo' (by linarith : -r ≤ r) hcont.continuousOn hy_mem
    rw [him, closure_Ioo (by linarith : (-b : ℝ) ≠ b)]
  have hcl3 : closure (f '' I₃) = Set.Ici (-b) := by
    have him : f '' I₃ = Set.Ioi (-b) := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        show -b < f s
        have hfac : f s + b = (s - r) ^ 2 * (s + 2 * r) := by simp only [f, b]; rw [ha_eq]; ring
        have hs' : r < s := hs
        have hpos : 0 < (s - r) ^ 2 * (s + 2 * r) :=
          mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
        linarith
      · intro hy
        show y ∈ f '' I₃
        let M : ℝ := max (r + 1) (|a| + |y| + 1)
        have hM1 : r + 1 ≤ M := le_max_left _ _
        have hM2 : |a| + |y| + 1 ≤ M := le_max_right _ _
        have hM_ge1 : 1 ≤ M := by linarith
        have hM_pos : 0 < M := by linarith
        have hhi : y < f M := by
          have haM : a * M ≤ |a| * M := mul_le_mul_of_nonneg_right (le_abs_self a) hM_pos.le
          have hyM : y ≤ |y| * M := by
            calc y ≤ |y| := le_abs_self y
              _ = |y| * 1 := (mul_one _).symm
              _ ≤ |y| * M := mul_le_mul_of_nonneg_left hM_ge1 (abs_nonneg y)
          have hcube : M ^ 3 ≥ (|a| + |y| + 1) * M := by
            calc M ^ 3 = M * M * M := by ring
              _ ≥ M * 1 * M := by nlinarith
              _ = M * M := by ring
              _ ≥ (|a| + |y| + 1) * M := by nlinarith
          simp only [f]
          linarith
        have hy_mem : y ∈ Set.Ioo (f r) (f M) := ⟨hf_pos_r ▸ hy, hhi⟩
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo (by linarith : r ≤ M) hcont.continuousOn hy_mem
        exact ⟨s, hs.1, hfs⟩
    rw [him, closure_Ioi (-b)]
  -- Step 3: Compute W_inf, W_1, Gamma on K = {-1, 1}
  have hK : IsCompact K := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  have hKne : K.Nonempty := ⟨1, by simp [K]⟩
  have hL : globalClosure S = Set.univ := by
    unfold globalClosure
    rw [closure_iUnion_of_finite]
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total y b with hy | hy
    · exact ⟨0, by simpa [S, hcl1] using hy⟩
    · exact ⟨2, by simpa [S, hcl3] using (show -b ≤ y by linarith)⟩
  have hWinf : W_inf S K = 0 := by
    apply le_antisymm _ (W_inf_nonneg S hK hKne)
    apply csSup_le (hKne.image _)
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hL, Metric.infDist_zero_of_mem (Set.mem_univ x)]
  have hW1 : W S K 1 = 1 - b := by
    apply le_antisymm
    · refine (W_le_menuErr S hK hKne {0} (Finset.singleton_nonempty 0) (by simp)).trans ?_
      rw [menuErr_le_iff S hKne {0} (Finset.singleton_nonempty 0) (1 - b) hK]
      intro x hxK
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, S,
        Matrix.cons_val_zero, hcl1]
      rcases hxK with rfl | rfl
      · rw [Metric.infDist_zero_of_mem (Set.mem_Iic.mpr (by linarith) : (-1 : ℝ) ∈ Set.Iic b)]
        linarith
      · calc Metric.infDist (1 : ℝ) (Set.Iic b)
            ≤ dist (1 : ℝ) b := Metric.infDist_le_dist_of_mem (le_rfl : b ∈ Set.Iic b)
          _ = 1 - b := by rw [Real.dist_eq, abs_of_pos (by linarith)]
    · apply le_csInf (W_set_nonempty S K le_rfl)
      rintro r₀ ⟨T, hT, hcard, rfl⟩
      have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
      fin_cases i
      · -- i = 0: (-∞, b], test at 1
        refine le_trans ?_ (menuPointErr_le_menuErr S hK {0} hT (by simp [K] : (1 : ℝ) ∈ K))
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, S,
          Matrix.cons_val_zero, hcl1]
        refine (Metric.le_infDist ⟨b, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_pos (by linarith [Set.mem_Iic.mp hy])]
        linarith [Set.mem_Iic.mp hy]
      · -- i = 1: [-b, b], test at 1
        refine le_trans ?_ (menuPointErr_le_menuErr S hK {1} hT (by simp [K] : (1 : ℝ) ∈ K))
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, S,
          Matrix.cons_val_one, Matrix.cons_val_zero, hcl2]
        have hb_mem : b ∈ Set.Icc (-b) b := ⟨by linarith, le_rfl⟩
        refine (Metric.le_infDist ⟨b, hb_mem⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_pos (by linarith [hy.2])]
        linarith [hy.2]
      · -- i = 2: [-b, ∞), test at -1
        refine le_trans ?_ (menuPointErr_le_menuErr S hK {2} hT (by simp [K] : (-1 : ℝ) ∈ K))
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, S,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hcl3]
        refine (Metric.le_infDist ⟨-b, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_neg (by linarith [Set.mem_Ici.mp hy])]
        linarith [Set.mem_Ici.mp hy]
  refine ⟨hopen, hrobust, hcl1, hcl2, hcl3, hWinf, hW1, ?_⟩
  simp [Gamma, E_fixed, hW1, hWinf]

end CubicPerturbationCounterexample

end StructureCompetition
