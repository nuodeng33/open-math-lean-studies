import Mathlib.Tactic

namespace MF25.ComplexAngleBoxes

/-- For the Gaussian l¹ norm used in all boxes, multiplication is
submultiplicative. This makes the same integer row sums operator bounds. -/
theorem gaussian_product (a b c d : ℝ) :
    |a*c-b*d|+|a*d+b*c| ≤ (|a|+|b|)*(|c|+|d|) := by
  calc
    |a*c-b*d|+|a*d+b*c| ≤ (|a*c|+|b*d|)+(|a*d|+|b*c|) :=
      add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ = _ := by simp only [abs_mul]; ring

/-- The scaled integer step and Lipschitz inequalities used by the verifier
imply strict self-mapping of the complex ball. -/
theorem integer_certificate {A H R n d : ℝ} (hA : 0<A) (hH : 0<H) (hR : 0<R)
    (h : d*H*R^2+n < A*H*R) :
    d/A+(n/(A*H*R))*(1/R) < 1/R := by
  field_simp [ne_of_gt hA,ne_of_gt hH,ne_of_gt hR]
  nlinarith

theorem geometric_count : 2*278+29=585 ∧ 1611+425+585*11=8471 := by decide

/-- A unique zero in a conjugation-stable box is fixed by conjugation. -/
theorem unique_conjugate {α : Type*} (conj : α → α) (P : α → Prop) (x : α)
    (hx : P x) (stable : ∀ y, P y → P (conj y)) (unique : ∀ y, P y → y = x) :
    conj x = x := unique _ (stable _ hx)

/-- Add real centres and nonreal conjugate pairs without double counting. -/
theorem certified_roots {α : Type*} [DecidableEq α] (conj : α → α)
    (hconj : Function.Injective conj) (old fresh pairs : Finset α)
    (hreal : Disjoint old fresh) (hpairs : Disjoint pairs (pairs.image conj))
    (hsep : Disjoint (old ∪ fresh) (pairs ∪ pairs.image conj))
    (h₁ : old.card = 29) (h₂ : fresh.card = 129) (h₃ : pairs.card = 278) :
    ((old ∪ fresh) ∪ (pairs ∪ pairs.image conj)).card = 714 := by
  rw [Finset.card_union_of_disjoint hsep, Finset.card_union_of_disjoint hreal,
    Finset.card_union_of_disjoint hpairs, Finset.card_image_of_injective _ hconj, h₁,h₂,h₃]

/-- The certified disjoint pole sectors contribute to one and the same fibre. -/
theorem current_lower_bound (N A Q O : ℕ) (hA : 1611 ≤ A) (hQ : 425 ≤ Q)
    (hO : 714*11 ≤ O) (hsum : A+Q+O ≤ N) : 9890 ≤ N := by omega

#print axioms unique_conjugate
#print axioms certified_roots
#print axioms current_lower_bound
#print axioms gaussian_product
#print axioms integer_certificate
#print axioms geometric_count
end MF25.ComplexAngleBoxes
