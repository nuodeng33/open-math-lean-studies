import PrimeDebitIsolated
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace PrimeDebit

variable {F : Type*} [Field F]

theorem small {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) {z : F}
    (hz : IsPrimitiveRoot z p) :
    z ≠ 0 ∧ z^2 ≠ 1 ∧ z^6 ≠ 1 := by
  refine ⟨hz.ne_zero (by omega),hz.pow_ne_one_of_pos_of_lt (by decide) (by omega),?_⟩
  intro e
  have h := hp.dvd_mul.mp (show p ∣ 2*3 from hz.dvd_of_pow_eq_one 6 e)
  rcases h with a | b
  · have := Nat.le_of_dvd (by decide : 0 < 2) a
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) b
    omega

theorem triangle {p r a : ℕ} (h : Hit p r a) :
    a+a+(p-2*a) = p ∧ 0 < p-2*a ∧ Nat.gcd a p = 1 ∧
      p - 3 < 2*(p-1-a) := by
  have k := h.2.1
  have l := h.1
  exact ⟨by omega,by omega,h.2.2.1,by omega⟩

theorem isolated {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p-1 ≤ 21)
    {z : F} (hz : IsPrimitiveRoot z p) (xs : List ℕ)
    (norm : ∀ r ∈ xs, 2 ≤ r ∧ 2*r ≤ p+1)
    (tr : Common xs → leftSide z = (xs.length:F))
    (tr' : Common xs → leftSide (z^2) = (xs.length:F)) :
    ∃ r ∈ xs, ∃ a, Hit p r a ∧ a+a+(p-2*a)=p ∧ 0 < p-2*a ∧
      Nat.gcd a p = 1 ∧ p - 3 < 2*(p-1-a) ∧
      ∀ m : ℕ, 0 < m → ¬ ∃ j k, canExtend p r a m j ∧
       canExtend p r a m k ∧ j+k ≤ m*(p-3) := by
  obtain ⟨e,f,g⟩ := small hp lo hz
  obtain ⟨r,j,a,h,w⟩ := supply hp lo hi e f g xs norm tr tr'
  obtain ⟨b,c,d,k⟩ := triangle h
  exact ⟨r,j,a,h,b,c,d,k,w⟩

end PrimeDebit
