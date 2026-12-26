module

public import StagesB.Scale

/-! The two sign symmetries hold on the complete families, not merely
after specialization. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 950000

variable {R : Type} [CommRing R]

lemma even_strip {j : ℕ} {p : R[X]}
    (h : ∀ i : ℕ, i%2 ≠ j%2 → p.coeff i = 0) (n : ℕ) (hn : n%2 ≠ 0) :
    (strip j p).coeff n = 0 := by
  rw [strip]
  split
  · exact h n (by omega)
  rw [coeff_divX]
  exact h _ (by omega)

lemma even_eval {p : R[X]} (h : ∀ i : ℕ, i%2 ≠ 0 → p.coeff i = 0) (t : R) :
    p.eval (-t) = p.eval t := by
  simp only [eval_eq_sum,Polynomial.sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i%2 = 0
  · have hi : (-t)^i = t^i := by
      conv_lhs => rw [show i = 2*(i/2) by omega,pow_mul,neg_sq,←pow_mul]
      rw [show 2*(i/2)=i by omega]
    rw [hi]
  rw [h i he,zero_mul,zero_mul]

lemma first_even (x : Labels R) (j : Fin 31) (n : ℕ) (hn : n%2 ≠ 0) :
    (family₁ x j).coeff n = 0 := even_strip (raw_coeff_zero x j) n hn

lemma second_even (x : Labels R) (j : Fin 31) (n : ℕ) (hn : n%2 ≠ 0) :
    (family₂ x j).coeff n = 0 :=
  even_strip (p := G₀ (lift src₂ x) j) (j := j.val/2) (quarter_support (support x j)) n hn

lemma first_flip (x : Labels R) (t : R) :
    scaledMap₁ (-t) x = scaledMap₁ t x := funext fun j => even_eval (first_even x j) t

lemma second_flip (x : Labels R) (t : R) :
    scaledMap₂ (-t) x = scaledMap₂ t x := funext fun j => even_eval (second_even x j) t

theorem reflect_F (x : Labels R) :
    values (F (scale src₁ (-1) x)) = scale dst₁ (-1) (values (F x)) := by
  rw [deformation₁,first_flip,at_one₁]

theorem reflect_G (x : Labels R) :
    G₀ (scale src₂ (-1) x) = scale dst₂ (-1) (G₀ x) := by
  rw [deformation₂,second_flip,at_one₂]

end
end MultiplicationBudget.StagesB
