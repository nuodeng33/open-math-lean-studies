module

public import LogRank.PolarSurplus

/-! A common positive surplus reaches seven eighths on each side at logarithmic additive cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem Surplus.widen (hu : 0 < u) (hs : Surplus f c u) :
    Frequent f (7/8) (7/8) c ∨ Surplus f (c+2) (u*(33/32)) := by
  obtain ⟨a,b,ha,hb,h,hp⟩ := hs
  by_cases ht : 1/8 ≤ a+b
  · right
    rcases le_total a b with hi | hi
    · exact one_or_two ha hb hu h hp ht hi
    exact (one_or_two hb ha hu (by linarith) hp.transpose (by linarith) hi).transpose
  exact Or.inl (hp.weaken (by linarith) (by linarith) le_rfl)

theorem Surplus.finite (hu : 0 < u) (hs : Surplus f c u)
    (h : 1 < u*(33/32)^k) : Frequent f (7/8) (7/8) (c+2*k) := by
  induction k generalizing c u with
  | zero =>
    obtain ⟨a,b,ha,hb,hh,_⟩ := hs
    rw [pow_zero,mul_one] at h
    linarith
  | succ k ih =>
    rcases hs.widen hu with hz | hz
    · exact hz.weaken le_rfl le_rfl (by omega)
    rw [pow_succ',← mul_assoc] at h
    exact (ih (by positivity) hz h).weaken le_rfl le_rfl (by omega)

theorem raise32 : (2 : ℝ) < (33/32)^32 := by norm_num

theorem Surplus.seven (hs : Surplus f c u) (hu : 1 ≤ u*2^n) :
    Frequent f (7/8) (7/8) (c+64*(n+1)) := by
  have hp : 0 < u := pos_of_mul_pos_left (zero_lt_one.trans_le hu) (by positivity)
  have hi : (2:ℝ)^n < (33/32)^(32*(n+1)) := by
    rw [pow_mul]
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self n)).trans_le
      (pow_le_pow_left₀ (by norm_num) raise32.le _)
  exact (hs.finite hp (hu.trans_lt (mul_lt_mul_of_pos_left hi hp))).weaken
    le_rfl le_rfl (by omega)

end LogRank.Polar
