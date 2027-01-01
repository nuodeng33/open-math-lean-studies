import LiftWitnessRepeated

namespace LiftWitness

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

variable {A V R : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] (d : Diagram A V R D)

variable (match_input : ∀ b, r.step (emit d b) = (2:ℕ) • emit d b)

theorem finite_criterion (b : V) :
    Few r.step (emit d b) ↔ ∃ n : ℕ, 0 < n ∧ ∃ x, d.ch x = n • b := by
  rw [few_iff,torsion]

include match_input in
theorem path (b : V) (a : ℕ) :
    seqAt r.step (emit d b) a = emit d ((2^a : ℕ) • b) := by
  rw [raw_iter _ _ _ (match_input b),map_nsmul]

include match_input in
theorem equal_step (v w : V) (a b : ℕ) :
    seqAt r.step (emit d v) a = seqAt r.step (emit d w) b ↔
      ∃ x, d.ch x = (2^a : ℕ) • v - (2^b : ℕ) • w := by
  rw [path r d match_input,path r d match_input,← sub_eq_zero,← map_sub,emit_iff]

theorem exact_repeat (v : V) {a b : ℕ} (hab : a < b) :
    seqAt r.step (emit d v) a = seqAt r.step (emit d v) b ↔
      ∃ x, d.ch x = (2^b - 2^a : ℕ) • v := by
  rw [← killed]
  refine ⟨collision_kills r _ _ _ hab, fun hz => ?_⟩
  have hpow : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) hab
  have hm := low_torsion r _ ⟨_,Nat.sub_pos_of_lt hpow,hz⟩
  rw [raw_iter _ _ 2 hm,raw_iter _ _ 2 hm,eq_comm,← sub_eq_zero,
      sub_eq_add_neg,← sub_nsmul _ hpow.le,hz]

end LiftWitness
