/-
From real quadratic-form bounds to the condition number, and the machine-checked part of
results.md Theorem 4 ("progression part plus an arbitrary sparse part").

`condLE_of_real_form` : if |fᵀ A_S f| ≤ Θ ‖f‖² for all real f and Θ < √p, then
  κ₂((Φ_p)_S) ≤ √((1 + Θ/√p)/(1 - Θ/√p)).

`progression_plus_condLE` : the assembly of Theorem 4, with its two number-theoretic inputs as
explicit hypotheses:
  (H0) |fᵀ A_{S₀} f| ≤ θ₀ ‖f‖²            -- supplied on paper by the repository's progression
                                           -- theorem (Heath-Brown–Pierce), θ₀ = o(√p);
  (HW) |∑_{z∈P_j} χ(x-z)χ(x'-z)| ≤ W      -- supplied on paper by Weil + completion (Lemma 4.1),
                                           -- W = 1 + 2√p(1+log p).
Neither input is formalized (Weil's bound and Burgess-type bounds are not in Mathlib).
-/
import PaleyFrame.RealForm

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

lemma χ_eq_ofReal (a : ZMod p) : χ p a = ((χr a : ℝ) : ℂ) := by
  simp [χ_apply, χr]

lemma sum_coe_map_some' {β : Type*} [AddCommMonoid β] (S : Finset (ZMod p)) (f : Option (ZMod p) → β) :
    ∑ j : (S.map (Function.Embedding.some)), f j.1 = ∑ x ∈ S, f (some x) := by
  rw [Finset.sum_coe_sort (S.map Function.Embedding.some) f, Finset.sum_map]; rfl

/-- The complex quadratic form of a real symmetric kernel reduces to real and imaginary parts. -/
lemma complex_form_eq (h4 : p % 4 = 1) (S : Finset (ZMod p)) (w : ZMod p → ℂ) :
    ∑ x ∈ S, ∑ y ∈ S, conj (w x) * w y * χ p (x - y) =
      ((Qf S (fun x => (w x).re) + Qf S (fun x => (w x).im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum, χ_eq_ofReal, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Qf, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  · simp only [Complex.im_sum, χ_eq_ofReal, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im]
    have hsym : ∑ x ∈ S, ∑ y ∈ S, (w x).im * (w y).re * χr (x - y) =
        ∑ x ∈ S, ∑ y ∈ S, (w x).re * (w y).im * χr (x - y) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [χr_symm h4]; ring
    have e : ∑ x ∈ S, ∑ y ∈ S, (((w x).re * (w y).re - -(w x).im * (w y).im) * 0 +
        ((w x).re * (w y).im + -(w x).im * (w y).re) * χr (x - y)) =
        ∑ x ∈ S, ∑ y ∈ S, (w x).re * (w y).im * χr (x - y) -
          ∑ x ∈ S, ∑ y ∈ S, (w x).im * (w y).re * χr (x - y) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [e, hsym, sub_self]

lemma norm_g (h4 : p % 4 = 1) : ‖g p‖ = Real.sqrt p := by
  rcases g_eq_pm h4 with h | h <;> rw [h] <;> simp [Real.sqrt_nonneg]

/-- Real quadratic-form bound ⇒ condition-number bound for finite column sets. -/
theorem condLE_of_real_form (h4 : p % 4 = 1) (S : Finset (ZMod p)) (Θ : ℝ) (hΘ0 : 0 ≤ Θ)
    (hΘ : Θ < Real.sqrt p) (H : ∀ f : ZMod p → ℝ, |Qf S f| ≤ Θ * n2 S f) :
    CondLE (colSub p (S.map Function.Embedding.some))
      (Real.sqrt ((1 + Θ / Real.sqrt p) / (1 - Θ / Real.sqrt p))) := by
  classical
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)
  apply condLE_of_gram_dev _ _ (div_nonneg hΘ0 hsp.le) ((div_lt_one hsp).2 hΘ)
  intro v
  let ext : Option (ZMod p) → ℂ := fun o => if h : o ∈ (S.map Function.Embedding.some) then v ⟨o, h⟩ else 0
  have hext : ∀ j : (S.map Function.Embedding.some), v j = ext j.1 := by
    intro j; simp only [ext]; rw [dif_pos j.2]
  let w : ZMod p → ℂ := fun x => ext (some x)
  have hA : ((sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec v) : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, conj (w x) * w y * colInner p (some x) (some y) := by
    rw [sqNorm_colSub]
    simp only [hext]
    exact double_sum_map_some S (fun o o' => conj (ext o) * ext o' * colInner p o o')
  have hB : sqNorm v = ∑ x ∈ S, Complex.normSq (w x) := by
    unfold sqNorm
    simp only [hext]
    exact sum_coe_map_some' S (fun o => Complex.normSq (ext o))
  have hC : ((sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec v) : ℝ) : ℂ) - ((sqNorm v : ℝ) : ℂ) =
      g p / p * ∑ x ∈ S, ∑ y ∈ S, conj (w x) * w y * χ p (x - y) := by
    rw [hA, hB]
    simp only [colInner_some_some h4]
    have : ∀ x y : ZMod p, conj (w x) * w y * (if x = y then (1 : ℂ) else g p * χ p (x - y) / p) =
        (if x = y then (Complex.normSq (w x) : ℂ) else 0) + g p / p * (conj (w x) * w y * χ p (x - y)) := by
      intro x y; split_ifs with h
      · subst h; simp [χ_apply, Complex.normSq_eq_conj_mul_self]
      · ring
    simp only [this, sum_add_distrib, sum_ite_eq, if_true, ← mul_sum]
    push_cast
    ring_nf
    simp [sum_ite_eq]
  rw [complex_form_eq h4] at hC
  set a : ZMod p → ℝ := fun x => (w x).re
  set b : ZMod p → ℝ := fun x => (w x).im
  have hab : n2 S a + n2 S b = sqNorm v := by
    rw [hB]; unfold n2; rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [a, b, Complex.normSq_apply]; ring
  have hreal : sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec v) - sqNorm v = (g p / p * ((Qf S a + Qf S b : ℝ) : ℂ)).re := by
    have := congrArg Complex.re hC
    simpa using this
  have habs : |sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec v) - sqNorm v| ≤ Real.sqrt p / p * |Qf S a + Qf S b| := by
    rw [hreal]
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_g h4, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hq : |Qf S a + Qf S b| ≤ Θ * sqNorm v := by
    rw [← hab]
    calc |Qf S a + Qf S b| ≤ |Qf S a| + |Qf S b| := abs_add_le _ _
      _ ≤ Θ * n2 S a + Θ * n2 S b := add_le_add (H a) (H b)
      _ = Θ * (n2 S a + n2 S b) := by ring
  have hpp : Real.sqrt p / p = 1 / Real.sqrt p := by
    have hq' : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [div_eq_div_iff (by exact_mod_cast hp.out.ne_zero) hsp.ne']; linear_combination hq'
  calc |sqNorm ((colSub p (S.map Function.Embedding.some)).mulVec v) - sqNorm v| ≤ Real.sqrt p / p * |Qf S a + Qf S b| := habs
    _ ≤ Real.sqrt p / p * (Θ * sqNorm v) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    _ = Θ / Real.sqrt p * sqNorm v := by rw [hpp]; ring

/-- **Theorem 4, machine-checked assembly** (finite columns; inputs H0 and HW as hypotheses).
With B = ∑_j (|P_j| + |T| W) and Θ = max θ₀ |T| + √B < √p, the support S₀ ⊔ T has
κ₂ ≤ √((1+Θ/√p)/(1-Θ/√p)). -/
theorem progression_plus_condLE (h4 : p % 4 = 1) (S0 T : Finset (ZMod p)) (hd : Disjoint S0 T)
    {r : ℕ} (P : Fin r → Finset (ZMod p)) (σ : ZMod p → Fin r) (hσ : ∀ z ∈ S0, z ∈ P (σ z))
    (W θ0 : ℝ) (hW0 : 0 ≤ W) (hθ0 : 0 ≤ θ0)
    (HW : ∀ j, ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → |∑ z ∈ P j, χr (x - z) * χr (x' - z)| ≤ W)
    (H0 : ∀ f, |Qf S0 f| ≤ θ0 * n2 S0 f)
    (hΘ : max θ0 T.card + Real.sqrt (∑ j, ((P j).card + T.card * W)) < Real.sqrt p) :
    CondLE (colSub p ((S0 ∪ T).map Function.Embedding.some))
      (Real.sqrt ((1 + (max θ0 T.card + Real.sqrt (∑ j, ((P j).card + T.card * W))) / Real.sqrt p) /
        (1 - (max θ0 T.card + Real.sqrt (∑ j, ((P j).card + T.card * W))) / Real.sqrt p))) := by
  have hB0 : ∀ j, (0 : ℝ) ≤ (P j).card + T.card * W := fun j => by positivity
  have hB : ∀ j (h f : ZMod p → ℝ), (cross T (P j) h f) ^ 2 ≤
      ((P j).card + T.card * W) * n2 T h * n2 (P j) f := by
    intro j h f
    refine (cross_sq_le T (P j) W hW0 (HW j) h f).trans ?_
    have : ((P j).card + (T.card - 1) * W : ℝ) ≤ (P j).card + T.card * W := by nlinarith
    have h1 := n2_nonneg T h; have h2 := n2_nonneg (P j) f
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h1) h2
    linarith
  have HX : ∀ h f, |cross T S0 h f| ≤ Real.sqrt (∑ j, ((P j).card + T.card * W)) *
      Real.sqrt (n2 T h) * Real.sqrt (n2 S0 f) :=
    fun h f => abs_cross_pieces T S0 P σ hσ _ hB0 hB h f
  apply condLE_of_real_form h4 (S0 ∪ T) _ (by positivity) hΘ
  intro f
  exact abs_Qf_union_le h4 S0 T hd θ0 _ hθ0 (Real.sqrt_nonneg _) H0 HX f

end PaleyFrame
