import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Ring

/-! A power-sum identity for the moving cycles. -/
open Finset MvPolynomial
namespace OddSlice
variable {I R : Type*} [Fintype I] [CommRing R]

noncomputable def elementary (z : I → R) (k : ℕ) : R :=
  eval z (esymm I R k)

def lowerOdd (z : I → R) (d : ℕ) : Prop :=
  ∀ k : ℕ, k < d → k % 2 = 1 → elementary z k = 0

theorem top_elementary (z : I → R) :
    elementary z (Fintype.card I) = ∏ i, z i := by
  unfold elementary esymm
  rw [show Fintype.card I = (univ : Finset I).card by simp, powersetCard_self]
  simp

theorem odd_step (z : I → R) (k : ℕ) (h : k % 2 = 1)
    (he : lowerOdd z k) : eval z (psum I R k) = (k:R) * elementary z k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk : 0 < k := by omega
    have hv : Even (k+1) := ⟨(k+1)/2, by omega⟩
    rw [psum_eq_mul_esymm_sub_sum I R k hk, hv.neg_one_pow, one_mul, map_sub,
      map_mul, map_natCast, map_sum]
    have go (a : ℕ × ℕ)
        (ha : a ∈ ((antidiagonal k).filter fun a : ℕ × ℕ => a.1 ∈ Set.Ioo 0 k)) :
        eval z ((-1) ^ a.1 * esymm I R a.1 * psum I R a.2) = 0 := by
      obtain ⟨han, haa⟩ := mem_filter.mp ha
      have hab := mem_antidiagonal.mp han
      obtain ⟨ha0,hak⟩ := Set.mem_Ioo.mp haa
      rw [map_mul, map_mul]
      by_cases hodd : a.1 % 2 = 1
      · have e : eval z (esymm I R a.1) = 0 := he a.1 hak hodd
        rw [e, mul_zero, zero_mul]
      · have h2 : a.2 % 2 = 1 := by omega
        have hlt : a.2 < k := by omega
        rw [ih a.2 hlt h2 (fun j hj => he j (lt_trans hj hlt)),
          he a.2 hlt h2, mul_zero, mul_zero]
    rw [sum_eq_zero go, sub_zero]
    rfl

theorem sum_identity (z : I → R) (p : ℕ) (hp : p % 2 = 1)
    (hc : Fintype.card I = p) (he : lowerOdd z p) :
    ∑ i, (z i)^p = (p:R) * ∏ i, z i := by
  have htop := top_elementary z
  rw [hc] at htop
  simpa only [psum, map_sum, map_pow, eval_X, htop] using odd_step z p hp he

end OddSlice
