import LiftWitnessProjected

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

variable (p : PowerLaw d)

theorem silent_pair {P G : Type*} [AddCommGroup P] [AddCommGroup G]
    (link : P →+ R) (trace : D →+ G)
    (seq : ∀ r, trace (d.forget r) = 0 ↔ ∃ y, link y = r)
    (inc : ∀ y, ∃ b, d.place b = link y)
    (hit : ∀ b, ∃ y, link y = d.place b) (z : D) :
    (trace z = 0 ↔ p.f z = (2:ℕ) • z) ∧
    Function.Bijective (embed d link trace seq hit) := by
  refine ⟨?_,bijective d link trace seq inc hit⟩
  rw [total d link trace seq inc hit,no_other_low]

theorem all_steps (z : D) :
    Few p.f z ↔ FiniteOrder z := by
  rw [finite_tail]
  constructor
  · rintro ⟨b,rfl,n,hn,x,hx⟩
    exact ⟨n,hn,(killed d _ _).mpr ⟨x,hx⟩⟩
  · rintro ⟨n,hn,he⟩
    obtain ⟨b,hb,hx⟩ := (identify d (fun v ⟨l,hl,eq⟩ => p.free v l hl eq) z n hn).mp he
    exact ⟨b,hb,n,hn,hx⟩

theorem few_at (b : V) : Few p.f (emit d b) ↔
    ∃ n : ℕ, 0 < n ∧ ∃ x, d.ch x = n • b := by
  rw [all_steps,torsion]

theorem repeat_exact (b : V) {i j : ℕ} (hij : i < j) :
    seqAt p.f (emit d b) i = seqAt p.f (emit d b) j ↔
    ∃ x, d.ch x = (2^j-2^i : ℕ) • b := by
  have hpow : (2:ℕ)^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
  rw [raw_iter _ _ _ (step_emit d p b),raw_iter _ _ _ (step_emit d p b),← killed,
    sub_nsmul _ hpow.le,← sub_eq_add_neg, sub_eq_zero,eq_comm]

end LiftWitness
