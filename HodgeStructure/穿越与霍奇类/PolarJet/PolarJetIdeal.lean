import PolarJetSwitch

namespace PolarJet

variable {R : Type*} [CommRing R]

theorem two_powers (I J : Ideal R) (n m : ℕ) :
    (I ⊔ J)^(n+m+1) ≤ I^(n+1) ⊔ J^(m+1) := by
  rw [← Ideal.add_eq_sup, ← Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i _
  by_cases hi : n+1 ≤ i
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right hi).trans le_sup_left))
  · refine Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
    omega

theorem all_powers {I : Type*} (f : I → Ideal R) (S : Finset I) (m : ℕ) :
    (S.sup f)^(S.card * m + 1) ≤ S.sup (fun i => (f i)^(m+1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sup_insert,Finset.sup_insert,
      Nat.add_mul,Nat.one_mul,Nat.add_comm (S.card * m) m]
    exact (two_powers _ _ m (S.card*m)).trans (sup_le_sup le_rfl ih)

theorem singletons {I : Type*} (f : I → R) (S : Finset I) (m : ℕ) :
    (S.sup (fun i => Ideal.span ({f i} : Set R)))^(S.card * m + 1) ≤
       S.sup (fun i => Ideal.span ({(f i)^(m+1)} : Set R)) := by
  simpa only [Ideal.span_singleton_pow] using
    all_powers (fun i => Ideal.span ({f i} : Set R)) S m

end PolarJet
