import LiftWitnessIterate

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

variable (p : PowerLaw d)

theorem rest_history (z : D) (n : ℕ) :
    rest d (seqAt p.f z n) = seqAt p.T (rest d z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seq_step,rest_step,ih,seq_step]

theorem rest_probed (z : D) : d.probe (rest d z) = 0 := by
  obtain ⟨r,rfl⟩ := d.onto z
  rw [rest_forget,residual_ker]

theorem no_other_low (z : D) :
    p.f z = (2:ℕ) • z ↔ ∃ b, emit d b = z := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := p.drop _ (rest_probed d z)
    apply (rest_iff d z).mp
    apply no_low p.T p.free hl
    rw [← rest_step,h,map_nsmul]
  · rintro ⟨b,rfl⟩
    exact step_emit d p b

theorem no_other_repeat (z : D) {i j : ℕ} (hij : i < j)
    (he : seqAt p.f z i = seqAt p.f z j) : ∃ b, emit d b = z := by
  obtain ⟨l,hl⟩ := p.drop _ (rest_probed d z)
  apply (rest_iff d z).mp
  apply no_repeat p.T p.free hl i j hij
  rw [← rest_history,← rest_history,he]

theorem finite_tail (z : D) :
    Few p.f z ↔ ∃ b, emit d b = z ∧ ∃ n : ℕ, 0 < n ∧ ∃ x, d.ch x = n • b := by
  constructor
  · intro hz
    obtain ⟨i,j,hij,he⟩ := repeated p.f z hz
    obtain ⟨b,rfl⟩ := no_other_repeat d p z hij he
    rw [raw_iter _ _ _ (step_emit d p b),raw_iter _ _ _ (step_emit d p b)] at he
    have hn : (2:ℕ)^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
    refine ⟨b,rfl,2^j-2^i,Nat.sub_pos_of_lt hn,(killed d b _).mp ?_⟩
    rw [sub_nsmul _ hn.le,he,add_neg_cancel]
  · rintro ⟨b,rfl,n,hn,x,hx⟩
    have hv := (killed d b n).mpr ⟨x,hx⟩
    apply (Set.finite_range (fun i : Fin n => i.val • emit d b)).subset
    rintro _ ⟨l,rfl⟩
    refine ⟨⟨2^l % n,Nat.mod_lt _ hn⟩,?_⟩
    rw [raw_iter _ _ _ (step_emit d p b)]
    exact (nsmul_eq_mod_nsmul _ hv).symm

end LiftWitness
