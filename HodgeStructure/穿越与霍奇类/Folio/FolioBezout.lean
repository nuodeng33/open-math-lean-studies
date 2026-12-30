import FolioIntegers

namespace Folio

theorem bezout_den (t : ℚ) :
    ∃ a b : ℤ, (den t)⁻¹ = (a : ℚ) + t * b := by
  let n : ℤ := t.num
  let d : ℤ := t.den
  have h : Int.gcd n d = 1 := by
    rw [Int.gcd_def]
    simpa [n,d] using t.reduced.gcd_eq_one
  have e := Int.gcd_eq_gcd_ab n d
  rw [h, Int.natCast_one] at e
  refine ⟨Int.gcdB n d,Int.gcdA n d,?_⟩
  apply mul_left_cancel₀ (den_nonzero t)
  rw [mul_inv_cancel₀ (den_nonzero t), mul_add,←mul_assoc (den t) t,recover_num,
      add_comm]
  have ec := congrArg (fun u : ℤ => (u:ℚ)) e
  simpa [n,d,den] using ec

theorem divide {t x : ℚ} (hx : Whole x) (ht : Whole (t*x)) :
    Whole ((den t)⁻¹ * x) := by
  obtain ⟨a,b,h⟩ := bezout_den t
  rw [h,add_mul,mul_comm t,mul_assoc]
  exact w_add (w_mul (w_int a) hx) (w_mul (w_int b) ht)

theorem lower (t : ℚ) :
    ∃ u : ℚ, Whole u ∧ Whole ((den t)⁻¹+t*u) := by
  obtain ⟨a,b,h⟩ := bezout_den t
  refine ⟨(-b:ℤ), w_int _, ?_⟩
  rw [h, Int.cast_neg, mul_neg,add_neg_cancel_right]
  exact w_int a

end Folio
