import RealSamples
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Sparse double interpolation at distinct positive real nodes. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrderWindow

/-- If each of the s distinct positive nodes occurs with multiplicity at
least m, the positive-root count includes at least m copies of each node. -/
theorem positive_multiplicities {s m : ℕ} (a : Fin s → ℝ)
    (ha : ∀ i, 0 < a i) (hi : Function.Injective a) (P : Polynomial ℝ)
    (hm : ∀ i, m ≤ P.rootMultiplicity (a i)) : m*s ≤ P.signVariations := by
  let S := Finset.univ.image a
  have hc : S.card = s := by
    rw [show S = _ from rfl, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have hsub : m • S.val ≤ P.roots.filter (0 < ·) := by
    apply Multiset.le_iff_count.mpr
    intro y
    rw [Multiset.count_nsmul]
    by_cases hy : y ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hy, mul_one]
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      rw [Multiset.count_filter_of_pos (p := fun z : ℝ => 0 < z) (ha i), count_roots]
      exact hm i
    · rw [Multiset.count_eq_zero_of_notMem hy, mul_zero]
      exact Nat.zero_le _
  have hcard := Multiset.card_le_card hsub
  rw [Multiset.card_nsmul, ← Multiset.countP_eq_card_filter] at hcard
  change m*S.card ≤ _ at hcard
  rw [hc] at hcard
  exact hcard.trans P.roots_countP_pos_le_signVariations

/-- Counting the value and derivative at each node rules out a nonzero
polynomial supported on at most twice the number of nodes. -/
theorem double_zero {s : ℕ} (a : Fin s → ℝ) (ha : ∀ i, 0 < a i)
    (hi : Function.Injective a) (P : Polynomial ℝ) (hc : P.support.card ≤ 2*s)
    (h : ∀ i, P.eval (a i) = 0)
    (hd : ∀ i, (Polynomial.derivative P).eval (a i) = 0) : P = 0 := by
  by_contra hp
  have hm (i : Fin s) : 2 ≤ P.rootMultiplicity (a i) :=
    (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨h i,hd i⟩
  exact (count_support P hp).not_ge (hc.trans (positive_multiplicities a ha hi P hm))

theorem sampled_derivative_eval (U : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    (derivative (sampled U w)).eval t = ∑ k ∈ U, w k * ((k : ℝ) * t^(k-1)) := by
  simp only [sampled, derivative_sum, derivative_monomial, eval_finsetSum,
    eval_monomial, mul_assoc]

/-- The sparse Hermite evaluation map has trivial kernel on any set of
2s distinct exponents, including when one of the exponents is zero. -/
theorem double_unique {s : ℕ} (a : Fin s → ℝ) (ha : ∀ i, 0 < a i)
    (hi : Function.Injective a) (U : Finset ℕ) (hu : U.card = 2*s) (v : U → ℝ)
    (h : ∀ i, (∑ k : U, v k * (a i)^k.val) = 0)
    (hd : ∀ i, (∑ k : U, v k * ((k.val : ℝ) * (a i)^(k.val-1))) = 0) : v = 0 := by
  let w : ℕ → ℝ := fun k => if hk : k ∈ U then v ⟨k,hk⟩ else 0
  have hw (k : U) : w k.val = v k := by simp [w,k.property]
  have hp : sampled U w = 0 := by
    apply double_zero a ha hi _ ((card_le_card (sampled_sub U w)).trans hu.le)
    · intro i
      rw [sampled_eval, ← sum_attach U]
      change (∑ k : U, w k.val * (a i)^k.val) = 0
      simpa only [hw] using h i
    · intro i
      rw [sampled_derivative_eval, ← sum_attach U]
      change (∑ k : U, w k.val * ((k.val : ℝ) * (a i)^(k.val-1))) = 0
      simpa only [hw] using hd i
  funext k
  have he := congrArg (fun P : Polynomial ℝ => P.coeff k.val) hp
  simpa [sampled_coeff,w,k.property] using he

end OrderWindow
end
