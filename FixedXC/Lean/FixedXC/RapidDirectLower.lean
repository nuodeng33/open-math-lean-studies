module

public import FixedXC.RapidDirect
public import FixedXC.DimensionBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FinCases

/-! The logarithmic estimate is within a logarithmic factor of optimal
even when the parameter gap is prescribed in advance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Direct

variable {n m d : ℕ} {Q : ℝ}

theorem independent_sample (hQ : 1 < Q) (n : ℕ) :
    ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ (∀ i j, i < j → Q * t i < t j) ∧
      AlgebraicIndependent ℚ t := by
  let S := {t : Fin n → ℝ | ∀ i, 0 < t i} ∩
    {t : Fin n → ℝ | ∀ i j, i < j → Q * t i < t j}
  have hs : IsOpen S := by
    unfold S
    apply IsOpen.inter
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)
    · simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦ ?_
      exact isOpen_lt (by fun_prop) (continuous_apply _)
  have hp : 1 < Q+1 := by linarith
  have hne : S.Nonempty := by
    refine ⟨fun i ↦ (Q+1)^i.val, fun _ ↦ pow_pos (zero_lt_one.trans hp) _, fun i j hij ↦ ?_⟩
    calc
      _ < (Q+1) * (Q+1)^i.val :=
        mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (zero_lt_one.trans hp) _)
      _ = (Q+1)^(i.val+1) := (pow_succ' _ _).symm
      _ ≤ (Q+1)^j.val := pow_le_pow_right₀ hp.le (Fin.lt_def.mp hij)
  obtain ⟨t, ⟨ht, hg⟩, hi⟩ := PolygonXC.Lower.independent_in_open hs hne
  exact ⟨t, ht, hg, hi⟩

private theorem parabola_extreme (t : Fin n → ℝ) (i : Fin n) :
    moment 2 (t i) ∈ (convexHull ℝ (Set.range (moment 2 ∘ t))).extremePoints ℝ := by
  have h : convexHull ℝ (Set.range (moment 2 ∘ t)) ⊆ {x : Point 2 | x 0 ^ 2 ≤ x 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      simp [moment]
    · intro x hx y hy a b ha hb hab
      have hsq : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) := even_two.convexOn_pow
      have he := hsq.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
      exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb))
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_forall_add_sub]
  refine ⟨subset_convexHull ℝ _ ⟨i,rfl⟩, fun v hp hm ↦ ?_⟩
  have h₁ : (t i + v 0)^2 ≤ (t i)^2 + v 1 := by simpa [moment] using h hp
  have h₂ : (t i - v 0)^2 ≤ (t i)^2 - v 1 := by simpa [moment] using h hm
  have hv : v 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h₁,h₂]) (sq_nonneg _))
  rw [hv] at h₁ h₂
  have hw : v 1 = 0 := by linarith only [h₁, h₂]
  ext j
  fin_cases j
  · exact hv
  · exact hw

theorem moment_lower (hd : 2 ≤ d) {t : Fin n → ℝ} (hi : AlgebraicIndependent ℚ t)
    (h : HasExtendedFormulation (convexHull ℝ (Set.range (moment d ∘ t))) m) :
    4*n ≤ (m+3)^2 := by
  let π : Point d →ₗ[ℝ] Point 2 :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x (Fin.castLE hd k))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hp := h.linear_image π
  rw [LinearMap.image_convexHull, ← Set.range_comp] at hp
  change HasExtendedFormulation (convexHull ℝ (Set.range (moment 2 ∘ t))) m at hp
  obtain ⟨k, g, hk, hmem⟩ := Lower.vertex_field (convex_convexHull ℝ _) hp
  let K := IntermediateField.adjoin ℚ (Set.range g)
  have hcount : n ≤ Fintype.card (Fin k) := by
    apply PolygonXC.Lower.card_le_generators hi g
    intro i
    have hi' : t i ∈ K := by simpa [moment] using hmem _ (parabola_extreme t i) 0
    exact isAlgebraic_algebraMap (A := ℝ) (⟨_, hi'⟩ : K)
  rw [Fintype.card_fin] at hcount
  exact (Nat.mul_le_mul_left 4 hcount).trans hk

/-- A family of arbitrarily prescribed multiplicative gaps also contains
examples of complexity at least `2√n−3`. -/
theorem moment_range (hd : 2 ≤ d) (hQ : 1 < Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ (∀ i j, i < j → Q * t i < t j) ∧
        2 * Real.sqrt n - 3 ≤
          (extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t))) : ℝ) ∧
        (extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t))) : ℝ) ≤
          C * (Real.sqrt n * Real.log n) := by
  obtain ⟨C, hp, h⟩ := moment_fixed_gap d hQ
  refine ⟨C, hp, fun n hn ↦ ?_⟩
  obtain ⟨t, ht, hg, hi⟩ := independent_sample hQ n
  obtain ⟨m, hm, he⟩ := h n hn t ht (fun i j h ↦ (hg i j h).le)
  refine ⟨t, ht, hg, ?_, (Nat.cast_le.mpr (extensionComplexity_le he)).trans hm⟩
  let x := extensionComplexity (convexHull ℝ (Set.range (moment d ∘ t)))
  have hu : (4 : ℝ) * n ≤ ((x : ℝ) + 3)^2 := by
    exact_mod_cast moment_lower hd hi (minimal_formulation (by omega) _)
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hu⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), h4] at hs
  exact sub_le_iff_le_add.mpr hs

end FixedXC.Direct
