import LiftWitnessOrbit

namespace LiftWitness

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

theorem collision_low (z : D) (a b : ℕ) (h : a < b)
    (he : seqAt r.step z a = seqAt r.step z b) :
    r.step z = (2:ℕ) • z := by
  apply r.low
  intro i
  have ht : (r.factor i)^a < (r.factor i)^b :=
    Nat.pow_lt_pow_right (by have := r.high i; omega) h
  apply distinct_scale _ _ _ ht r.reg
  rw [← read_iter,← read_iter,he]

theorem collision_kills (z : D) (a b : ℕ) (h : a < b)
    (he : seqAt r.step z a = seqAt r.step z b) : (2^b-2^a : ℕ) • z = 0 := by
  have hpow : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) h
  have hl := collision_low r z _ _ h he
  rw [raw_iter _ _ 2 hl,raw_iter _ _ 2 hl] at he
  rw [sub_nsmul _ hpow.le,he,add_neg_cancel]

theorem few_iff (z : D) : Few r.step z ↔ FiniteOrder z := by
  refine ⟨fun hz => ?_,finite_steps r z⟩
  obtain ⟨a,b,h,he⟩ := repeated r.step z hz
  exact ⟨2^b-2^a,Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) h),
    collision_kills r z a b h he⟩

end LiftWitness
