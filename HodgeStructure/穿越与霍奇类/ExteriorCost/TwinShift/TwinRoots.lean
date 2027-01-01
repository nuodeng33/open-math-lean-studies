import TwinSegment

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R] [IsDomain R] {z : R} {m : ℕ}

theorem periodic (hz : z^m=1) : (segment z 0 m).comp (C z*X) = segment z 0 m := by
  rw [seg_move]
  have e := seg_cat z 0 1 m
  rw [Nat.add_comm 1 m, seg_succ z 0 m] at e
  have h : segment z 0 1 = 1-X := by simp [segment,edge]
  have ne : (1-X:R[X]) ≠ 0 := by
    intro t
    have v := congrArg (fun p => p.coeff 0) t
    simp at v
  rw [h,Nat.zero_add,Nat.zero_add,show edge z m=1-X by simp [edge,hz],mul_comm (segment z 0 m)] at e
  exact mul_left_cancel₀ ne e

theorem initial (hz : z^m=1) (hp : ∀ i, 0<i → i<m → z^i≠1)
    {i : ℕ} (hi : 0<i) (hm : i<m) : (segment z 0 m).coeff i = 0 := by
  have u := congrArg (fun p => p.coeff i) (periodic hz)
  rw [comp_C_mul_X_coeff] at u
  by_contra h
  exact hp i hi hm (mul_left_cancel₀ h (u.trans (mul_one _).symm))

theorem full_cycle (hz : z^m=1) (hp : ∀ i, 0<i → i<m → z^i≠1)
    (hm : 0<m) : segment z 0 m=1-X^m := by
  have e : segment z 0 m = 1 + C ((segment z 0 m).coeff m)*X^m := by
    ext i
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    by_cases h0 : i=0
    · subst i
      rw [seg_zero]
      simp [Nat.ne_of_lt hm]
    rw [ite_eq_right h0]
    rcases lt_trichotomy i m with h|h|h
    · rw [initial hz hp (by omega) h, ite_eq_right h.ne]
      simp
    · simp [h]
    · rw [coeff_eq_zero_of_natDegree_lt ((seg_deg z 0 m).trans_lt h), ite_eq_right h.ne']
      simp
  have s : eval 1 (segment z 0 m)=0 := by
    have c := seg_cat z 0 1 (m-1)
    rw [show 1+(m-1)=m by omega] at c
    rw [← c,eval_mul, show segment z 0 1 = 1-X by simp [segment,edge]]
    simp
  rw [e] at s ⊢
  simp at s
  have v := eq_neg_of_add_eq_zero_right s
  rw [v]
  simp [sub_eq_add_neg]

end TwinShift
