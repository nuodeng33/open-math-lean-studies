import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionFreeFifth

/-- At odd ramification, 6*r is twice an odd integer. Both candidate
orders are even, so neither can give the required tie. -/
theorem order_parity {n u r d0 q0 dOrder qOrder : ℤ}
    (hn : Odd n) (hu : Odd u) (hd : Odd d0) (hq : Even q0)
    (hr : 7*r = n*u) (hdv : dOrder = n*d0 + 3*r) (hqv : qOrder = n*q0 - 4*r) :
    Odd r ∧ Even dOrder ∧ Even qOrder ∧ 6*r ≠ 2*min dOrder qOrder ∧
      ∀ e : ℤ, Even e → 6*r ≠ 2*e := by
  obtain ⟨a, ha⟩ := hn.mul hu
  obtain ⟨b, hb⟩ := hn.mul hd
  obtain ⟨c, hc⟩ := hq.mul_left n
  have hro : Odd r := ⟨a - 3*r, by omega⟩
  obtain ⟨k, hk⟩ := hro
  have hde : Even dOrder := ⟨b + 3*k + 2, by omega⟩
  have hqe : Even qOrder := ⟨c - 2*r, by omega⟩
  have hne : ∀ e : ℤ, Even e → 6*r ≠ 2*e := by
    rintro e ⟨j, hj⟩
    omega
  refine ⟨⟨k, hk⟩, hde, hqe, hne _ ?_, hne⟩
  rcases le_total dOrder qOrder with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The special direction q = 0, d = 1, R = 0 is inconsistent. -/
theorem special_direction {K : Type*} [Field K] [CharZero K] {F e : K}
    (hf : 2*(1-F) = 0) (he : e^2 = 0) (hg : 128*F + 128*F*e + 71 = 0) : False := by
  have hz : e = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h he
  have hn : (199 : K) = 0 := by linear_combination hg + 64*hf - 128*F*hz
  exact (by norm_num : (199 : K) ≠ 0) hn

#print axioms order_parity
#print axioms special_direction

end MF25.ReflectionFreeFifth
