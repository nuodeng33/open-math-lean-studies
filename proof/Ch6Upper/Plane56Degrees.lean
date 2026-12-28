module
public import Ch6Upper.Plane56Chart

@[expose] public section

/-! The two equal-head products introduce degrees 28 and 24.
    This verifies the pivot pattern without assumptions on genericity. -/
namespace Ch6Upper.Plane56.Word
open Polynomial MultiplicationBudget Ch6Upper.BoxInverse Ch6Upper.Eight55
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

private lemma natDegree_rLinAux_le (d : ℕ) :
    ∀ (acc : ℝ[X]) (cs : List ℝ) (bs : List ℝ[X]),
      acc.natDegree ≤ d → (∀ P ∈ bs, P.natDegree ≤ d) →
      (rLinAux acc cs bs).natDegree ≤ d
  | _acc, [], _, hacc, _ => hacc
  | _acc, _ :: _, [], hacc, _ => hacc
  | acc, c :: cs, b :: bs, hacc, hbs =>
    natDegree_rLinAux_le d (acc + C c * b) cs bs
      (natDegree_add_le_of_degree_le hacc
        (le_trans (natDegree_C_mul_le c b) (hbs b (List.mem_cons_self ..))))
      (fun P hP => hbs P (List.mem_cons_of_mem _ hP))

private lemma natDegree_rLin_le (d : ℕ) (cs : List ℝ) (bs : List ℝ[X])
    (hbs : ∀ P ∈ bs, P.natDegree ≤ d) : (rLin cs bs).natDegree ≤ d :=
  natDegree_rLinAux_le d 0 cs bs (by simp) hbs

private lemma keep {p q : ℝ[X]} {d k : ℕ} (hp : p.natDegree = d)
    (hq : q.natDegree ≤ k) (lt : k < d) : (p+q).natDegree = d :=
  (natDegree_add_eq_left_of_natDegree_lt (hq.trans_lt (lt.trans_eq hp.symm))).trans hp

private lemma keep_sub {p q : ℝ[X]} {d k : ℕ} (hp : p.natDegree = d)
    (hq : q.natDegree ≤ k) (lt : k < d) : (p-q).natDegree = d :=
  (natDegree_sub_eq_left_of_natDegree_lt (hq.trans_lt (lt.trans_eq hp.symm))).trans hp

theorem mul_exact {p q : ℝ[X]} {d e : ℕ} (hp : p.natDegree = d)
    (hq : q.natDegree = e) (hd : 0 < d) (he : 0 < e) :
    (p*q).natDegree = d+e := by
  rw [natDegree_mul (ne_zero_of_natDegree_gt (hd.trans_eq hp.symm))
    (ne_zero_of_natDegree_gt (he.trans_eq hq.symm)),hp,hq]

private lemma extra (a : ℝ) (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    (C a * p).natDegree ≤ n := (natDegree_C_mul_le _ _).trans hp

theorem dQ (z : VecN 55) : (Q z).natDegree = 4 :=
  keep (natDegree_X_pow (R:=ℝ) 4) (natDegree_C_mul_X_pow_le _ 3) (by decide)

theorem dL (z : VecN 55) : (L z).natDegree = 5 :=
  keep (natDegree_X_pow (R:=ℝ) 5) (natDegree_C_mul_X_pow_le _ 3) (by decide)

theorem dH (z : VecN 55) : (H z).natDegree = 10 := by
  unfold H Hpoly
  exact keep (keep (keep (keep (keep (natDegree_X_pow 10)
    (natDegree_C_mul_X_pow_le _ 9) (by decide))
    (natDegree_C_mul_X_pow_le _ 8) (by decide))
    (natDegree_C_mul_X_pow_le _ 7) (by decide))
    (natDegree_C_mul_X_pow_le _ 6) (by decide))
    (natDegree_C_mul_X_pow_le _ 3) (by decide)

theorem dquad (a : ℝ) : ((X:ℝ[X])^2 + C a*X).natDegree = 2 :=
  keep (natDegree_X_pow 2) (extra _ _ natDegree_X.le) (by decide)

theorem dquart (z : VecN 55) (a : ℝ) : (Q z + C a*X^2).natDegree = 4 :=
  keep (dQ z) (natDegree_C_mul_X_pow_le _ 2) (by decide)

theorem dfifth (z : VecN 55) (a b c : ℝ) :
    (L z + C a*Q z + C b*X^2 + C c*X).natDegree = 5 :=
  keep (keep (keep (dL z) (extra _ _ (dQ z).le) (by decide))
    (natDegree_C_mul_X_pow_le _ 2) (by decide))
    (extra _ _ natDegree_X.le) (by decide)

private lemma du (z : VecN 55) : ∀ p ∈ U z, p.natDegree ≤ 5 := by
  intro p hp
  simp only [U,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact (dL z).le
  · exact (dQ z).le.trans (by decide)
  · simp
  · simp

private lemma dv (z : VecN 55) : ∀ p ∈ V z, p.natDegree ≤ 10 := by
  intro p hp
  rcases List.mem_cons.mp hp with e|ha
  · rw [e]; exact (dH z).le
  · exact (du z p ha).trans (by decide)

theorem dI (z : VecN 55) : (I z).natDegree = 10 :=
  keep (dH z) (natDegree_rLin_le _ _ _ (du z)) (by decide)

theorem dJ (z : VecN 55) : (J z).natDegree = 4 := by
  refine keep (dQ z) (natDegree_rLin_le 2 _ _ ?_) (by decide)
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> simp

theorem dT (z : VecN 55) : (T z).natDegree = 14 :=
  mul_exact (dI z) (dJ z) (by decide) (by decide)

theorem dM (z : VecN 55) : (M z).natDegree = 14 :=
  keep (dT z) (natDegree_rLin_le _ _ _ (dv z)) (by decide)

theorem dR (z : VecN 55) : (R z).natDegree = 10 :=
  keep (dH z) (natDegree_rLin_le _ _ _ (du z)) (by decide)

private lemma dN (z : VecN 55) : (N z).natDegree ≤ 10 := natDegree_rLin_le _ _ _ (dv z)
private lemma dK (z : VecN 55) : (K z).natDegree ≤ 10 := natDegree_rLin_le _ _ _ (dv z)

private lemma low_mul {p q : ℝ[X]} (hp : p.natDegree ≤ 10) (hq : q.natDegree ≤ 10) :
    (p*q).natDegree ≤ 20 := natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem dB (z : VecN 55) : (B z).natDegree = 24 :=
  keep_sub (mul_exact (dM z) (dR z) (by decide) (by decide))
    (low_mul (dN z) (dK z)) (by decide)

theorem dA (z : VecN 55) : (A z).natDegree = 28 := by
  unfold A
  simp only [sq]
  refine keep (keep_sub (mul_exact (dM z) (dM z) (by decide) (by decide))
    (low_mul (dN z) (dN z)) (by decide)) (extra _ _ (n:=20) ?_) (by decide)
  rw [sub_eq_add_neg]
  refine natDegree_add_le_of_degree_le (low_mul (dR z).le (dR z).le) ?_
  rw [natDegree_neg]
  exact low_mul (dK z) (dK z)

theorem four_factors (z : VecN 55) (l : ℝ) :
    (M z + C l * R z - N z - C l * K z).natDegree = 14 ∧
    (M z + C l * R z + N z + C l * K z).natDegree = 14 ∧
    (M z - C l * R z - N z + C l * K z).natDegree = 14 ∧
    (M z - C l * R z + N z - C l * K z).natDegree = 14 := by
  have a := keep (dM z) (extra l _ (dR z).le) (by decide)
  have b := keep_sub (dM z) (extra l _ (dR z).le) (by decide)
  have c := extra l _ (dK z)
  exact ⟨keep_sub (keep_sub a (dN z) (by decide)) c (by decide),
    keep (keep a (dN z) (by decide)) c (by decide),
    keep (keep_sub b (dN z) (by decide)) c (by decide),
    keep_sub (keep b (dN z) (by decide)) c (by decide)⟩

private lemma dw (z : VecN 55) : ∀ p ∈ W z, p.natDegree ≤ 24 := by
  intro p hp
  rw [show W z = B z :: T z :: (V z ++ [1]) from rfl] at hp
  rcases List.mem_cons.mp hp with e|ha
  · rw [e]; exact (dB z).le
  rcases List.mem_cons.mp ha with e|ha
  · rw [e]; exact (dT z).le.trans (by decide)
  rcases List.mem_append.mp ha with h|h
  · exact (dv z _ h).trans (by decide)
  · simp only [List.mem_singleton] at h
    simp [h]

theorem dF (z : VecN 55) : (F z).natDegree = 28 :=
  keep (dA z) (natDegree_rLin_le _ _ _ (dw z)) (by decide)

theorem dG (z : VecN 55) : (G z).natDegree = 28 := by
  refine keep (dA z) (natDegree_rLin_le 24 _ _ ?_) (by decide)
  intro p hp
  apply dw
  rw [show W z = Wp z ++ [1] from rfl]
  exact List.mem_append.mpr (.inl hp)

#print axioms dB
#print axioms four_factors
#print axioms dF
#print axioms dG
end
end Ch6Upper.Plane56.Word
