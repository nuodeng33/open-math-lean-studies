import SevenEqualityCore

/-! The proportionalities in the equality case by eliminating the common top coefficient. -/
namespace Chapter10.SevenEquality
open Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {s : Finset ℝ} {p a b f g d c e : ℝ[X]} {u v : ℝ}

theorem scaled_square {a b : ℝ[X]} {α β : ℝ}
    (hα : α ≠ 0) (sq : C α * b^2 = C β * a^2)
    {t : ℝ} (ha : eval t a ≠ 0) (hb : eval t b ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ b = C k * a := by
  have ev := congrArg (eval t) sq
  rw [eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow] at ev
  let k := eval t b / eval t a
  have nk : k ≠ 0 := div_ne_zero hb ha
  have ratio : β = α*k^2 := by
    unfold k
    rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 2 ha)]
    exact ev.symm
  have square : b^2 = (C k * a)^2 := by
    rw [ratio,map_mul,map_pow,mul_assoc] at sq
    rw [mul_pow]
    exact mul_left_cancel₀ (C_ne_zero.mpr hα) sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq
  · exact ⟨k,nk,eq⟩
  · exact ⟨-k,neg_ne_zero.mpr nk,by rw [map_neg,neg_mul];exact eq⟩

theorem cross_scale (h₁ : OnList s (f^2-a^2*d)) (h₂ : OnList s (g^2-b^2*d))
    (n₁ : f^2-a^2*d ≠ 0) (n₂ : g^2-b^2*d ≠ 0) (cross : a*g = b*f)
    (hs : s.Nonempty) : ∃ k : ℝ, k ≠ 0 ∧ b = C k * a := by
  let P := f^2-a^2*d
  let Q := g^2-b^2*d
  have x : a^2*Q=b^2*P := by
    dsimp only [P,Q]
    linear_combination (a*g+b*f)*cross
  have eq := h₁.relation h₂
  have sq : C (P.coeff s.card)*b^2=C (Q.coeff s.card)*a^2 := by
    apply mul_right_cancel₀ n₁
    change _ * P = _ * P
    rw [mul_assoc,←x]
    rw [mul_left_comm,show C (P.coeff s.card)*Q=C (Q.coeff s.card)*P from eq]
    ring
  obtain ⟨t,ht⟩ := hs
  exact scaled_square (h₁.top n₁) sq (h₁.no_zero n₁ ht) (h₂.no_zero n₂ ht)

#print axioms cross_scale
end
end Chapter10.SevenEquality
