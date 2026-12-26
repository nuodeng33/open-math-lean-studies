module

public import Ch6Upper.Plane56Chart

/-! The center condition is an identity in all 55 coordinates. -/

@[expose] public section
namespace Ch6Upper.Plane56
open Polynomial MultiplicationBudget Ch6Upper.BoxInverse Ch6Upper.Eight55
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

private lemma natDegree_C_mul_le (c : ℝ) (P : ℝ[X]) : (C c * P).natDegree ≤ P.natDegree :=
  le_trans natDegree_mul_le (by simp)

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

private lemma plus {p q : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p+q).natDegree ≤ d := natDegree_add_le_of_degree_le hp hq

private lemma sub {p q : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p-q).natDegree ≤ d := by
  rw [sub_eq_add_neg]
  exact plus hp (by rw [natDegree_neg]; exact hq)

private lemma times {p q : ℝ[X]} {d e : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ e) :
    (p*q).natDegree ≤ d+e := natDegree_mul_le.trans (Nat.add_le_add hp hq)

private lemma cpow (c : ℝ) (d : ℕ) : (C c * (X : ℝ[X])^d).natDegree ≤ d :=
  (natDegree_C_mul_le _ _).trans (by simp)

private lemma u_deg (z : VecN 55) : ∀ p ∈ U z, p.natDegree ≤ 5 := by
  intro p hp
  simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · unfold L Rpoly
    compute_degree!
  · unfold Q Qpoly
    compute_degree!
  · compute_degree!
  · compute_degree!

private lemma h_deg (z : VecN 55) : (H z).natDegree ≤ 10 := by
  unfold H Hpoly
  compute_degree!

private lemma v_deg (z : VecN 55) : ∀ p ∈ V z, p.natDegree ≤ 10 := by
  intro p hp
  rcases List.mem_cons.mp hp with eq | hh
  · rw [eq]
    exact h_deg z
  · exact (u_deg z p hh).trans (by decide)

private lemma t_gap (z : VecN 55) :
    ∃ p : ℝ[X], p.natDegree ≤ 12 ∧ T z = X^14 + p := by
  let t := z 0
  let s := C (eighth t (z 1) (z 2)) * X ^ 8 + C (z 3) * X ^ 7 +
           C (z 4) * X ^ 6 + C (z 5) * X ^ 3 + rLin [z 6,z 7,z 8,z 9] (U z)
  let u := rLin [z 10,z 11] [X^2,X]
  have hs : s.natDegree ≤ 8 := by
    apply plus
    · compute_degree!
    · exact (natDegree_rLin_le 5 _ _ (u_deg z)).trans (by decide)
  have hu : u.natDegree ≤ 2 := by
    apply natDegree_rLin_le
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> compute_degree!
  have ej : J z = X^4 + C t * X^3 + u := rfl
  have ei : I z = X^10 - C t * X^9 + s := by
    unfold I H Hpoly
    dsimp only [s,t]
    rw [map_neg]
    ring
  have hj : (J z).natDegree ≤ 4 := by
    rw [ej]
    exact plus (by compute_degree!) (hu.trans (by decide))
  refine ⟨X^10 * u - C t * X^9 * (C t * X^3 + u) + s * J z, ?_, ?_⟩
  · refine plus (sub ?_ ?_) (times hs hj)
    · exact times (d:=10) (by simp) hu
    · exact times (cpow t 9) (plus (cpow t 3) (hu.trans (by decide)))
  · unfold T
    rw [ei, ej]
    ring

private lemma mul_gap {a b : ℝ[X]} {d e : ℕ} (h : e ≤ d)
    (ha : ∃ p : ℝ[X], p.natDegree ≤ e ∧ a = X^d + p)
    (hb : ∃ p : ℝ[X], p.natDegree ≤ e ∧ b = X^d + p) :
    ∃ p : ℝ[X], p.natDegree ≤ d+e ∧ a*b = X^(d+d) + p := by
  obtain ⟨p,hp,ea⟩ := ha
  obtain ⟨q,hq,eb⟩ := hb
  refine ⟨X^d * q + X^d * p + p*q, ?_, ?_⟩
  · have x : ((X : ℝ[X])^d).natDegree ≤ d := by simp
    exact plus (plus (times x hq) (times x hp)) (times (hp.trans h) hq)
  · rw [ea,eb,pow_add]
    ring

private lemma add_gap {a b : ℝ[X]} {d e : ℕ}
    (ha : ∃ p : ℝ[X], p.natDegree ≤ e ∧ a = X^d + p) (hb : b.natDegree ≤ e) :
    ∃ p : ℝ[X], p.natDegree ≤ e ∧ a+b = X^d + p := by
  obtain ⟨p,hp,ea⟩ := ha
  exact ⟨p+b,plus hp hb,by rw [ea,add_assoc]⟩

private lemma gap_deg {a : ℝ[X]} {d e : ℕ} (h : e ≤ d)
    (ha : ∃ p : ℝ[X], p.natDegree ≤ e ∧ a = X^d + p) : a.natDegree ≤ d := by
  obtain ⟨p,hp,rfl⟩ := ha
  exact plus (by simp) (hp.trans h)

theorem output_gap (z : VecN 55) :
    ∃ p : ℝ[X], p.natDegree ≤ 54 ∧ output z = X^56 + p := by
  have mt : ∃ p : ℝ[X], p.natDegree ≤ 12 ∧ M z = X^14 + p :=
    add_gap (t_gap z) ((natDegree_rLin_le 10 _ _ (v_deg z)).trans (by decide))
  have hn : (N z).natDegree ≤ 10 := natDegree_rLin_le 10 _ _ (v_deg z)
  have hk : (K z).natDegree ≤ 10 := natDegree_rLin_le 10 _ _ (v_deg z)
  have hr : (R z).natDegree ≤ 10 :=
    plus (h_deg z) ((natDegree_rLin_le 5 _ _ (u_deg z)).trans (by decide))
  have hb : (B z).natDegree ≤ 24 :=
    sub (times (gap_deg (by decide) mt) hr) ((times hn hk).trans (by decide))
  have ha : ∃ p : ℝ[X], p.natDegree ≤ 26 ∧ A z = X^28 + p := by
    have et : A z = M z * M z + (C (z 31) * (R z * R z - K z * K z) - N z * N z) := by
      unfold A
      ring
    rw [et]
    refine add_gap (mul_gap (by decide) mt mt) (sub ?_ ((times hn hn).trans (by decide)))
    exact (natDegree_C_mul_le _ _).trans ((sub (times hr hr) (times hk hk)).trans (by decide))
  have hw : ∀ p ∈ W z, p.natDegree ≤ 24 := by
    intro p hp
    have decomp : W z = B z :: T z :: (V z ++ [1]) := rfl
    rw [decomp] at hp
    rcases List.mem_cons.mp hp with he | ht
    · rw [he]
      exact hb
    rcases List.mem_cons.mp ht with he | ht
    · rw [he]
      exact (gap_deg (by decide) (t_gap z)).trans (by decide)
    rcases List.mem_append.mp ht with he | he
    · exact (v_deg z p he).trans (by decide)
    · simp only [List.mem_singleton] at he
      simp [he]
  have hg : ∀ p ∈ Wp z, p.natDegree ≤ 24 := by
    intro p hp
    apply hw
    rw [show W z = Wp z ++ [1] from rfl]
    exact List.mem_append.mpr (.inl hp)
  have hf : ∃ p : ℝ[X], p.natDegree ≤ 26 ∧ F z = X^28 + p :=
    add_gap ha ((natDegree_rLin_le 24 _ _ hw).trans (by decide))
  have hq : ∃ p : ℝ[X], p.natDegree ≤ 26 ∧ G z = X^28 + p :=
    add_gap ha ((natDegree_rLin_le 24 _ _ hg).trans (by decide))
  exact add_gap (mul_gap (by decide) hf hq) ((natDegree_rLin_le 24 _ _ hw).trans (by decide))

theorem output_head (z : VecN 55) :
    (output z).natDegree ≤ 56 ∧ (output z).coeff 56 = 1 ∧ (output z).coeff 55 = 0 := by
  obtain ⟨p,hp,e⟩ := output_gap z
  rw [e]
  refine ⟨plus (by simp) (hp.trans (by decide)),?_,?_⟩
  · simp [coeff_X_pow,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 54 < 56))]
  · simp [coeff_X_pow,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 54 < 55))]

#print axioms output_gap
#print axioms output_head
end
end Ch6Upper.Plane56
