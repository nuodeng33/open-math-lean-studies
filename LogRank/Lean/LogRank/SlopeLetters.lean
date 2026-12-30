module

public import LogRank.SlopeEnergy

/-! Count only active letters and absorb the change of alphabet base at each stage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

theorem calls (h : Settings p s B k c) (ht : t ≤ 8001*p) : 2*k*t ≤ B :=
  (Nat.mul_le_mul_left _ ht).trans h.count

theorem length (h : Settings p s B k c) (ht : t ≤ 8001*p) :
    lastLength t k + lastLength t k + 1 ≤ B := by
  apply le_trans _ h.length
  rw [length_eq,length_eq]
  have he := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0 < 4) ht)
  omega

theorem letters (h : Settings p s B k c) (ht : t ≤ 8001*p) :
    charge B t * ((8*k)^t*k) ≤ B^8029 := by
  have h₀ := h.toParameters.lo
  have hk : k ≤ B := by
    have : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
    omega
  have hscale : (1000*(8*k))^t ≤ B^8025 := by
    have hc := h.one
    have hh : (1000:ℝ)*(8*(k:ℝ)) ≤ c^1002 := by
      rw [pow_succ']
      exact mul_le_mul h.floor h.room (by positivity) (by positivity)
    have hz : ((1000:ℝ)*(8*(k:ℝ)))^t ≤ (B:ℝ)^8025 := by
      apply (pow_le_pow_left₀ (by positivity) hh _).trans
      rw [h.base,← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ hc (by omega)
    exact_mod_cast hz
  apply le_trans _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left (B^3) hk) hscale |>.trans_eq (by rw [← pow_succ,← pow_add]))
  rw [charge,mul_pow 1000 (8*k)]
  exact le_of_eq (by ring)

theorem alphabet (h : Settings p s B k c) (ht : t ≤ 8001*p)
    (hd : d ≤ B^(charge B t*((8*k)^t*k))) : d ≤ 2^(B^8030) := by
  apply hd.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul,show B^8030 = B*B^8029 by rw [pow_succ']]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (letters h ht))

theorem rank_cap (h : Settings p s B k c) (hr : r+1 ≤ B^(34627200*p)) :
    r+1 ≤ 2^(B^3) :=
  width_to_cap h.toParameters.lo (by have := h.cap;omega) hr

end LogRank.Slope
