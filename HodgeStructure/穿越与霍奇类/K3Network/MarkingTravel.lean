import MarkingParity

namespace K3Marking.Form

open Module LinearMap

variable {X : Type} [AddCommGroup X] [Module F X] (Q : Form X)

theorem follow_snoc (M : Submodule F X) (us : List X) (u : X) :
    Q.follow M (us ++ [u]) = Q.follow (Q.swing u M) us := by
  induction us with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append, follow, ih, follow]

variable [FiniteDimensional F X] {d : ℕ}

theorem toward (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B) (hne : A ≠ B) :
    ∃ u : X, Q.q u = 1 ∧ finrank F ↥(A ⊓ B) + 1 = finrank F ↥(Q.swing u A ⊓ B) := by
  have hn : ¬ A ≤ B := fun h =>
    hne (Submodule.eq_of_le_of_finrank_le h (by rw [hA.2, hB.2]))
  have hex : ∃ a ∈ A, ∃ b ∈ B, Q.b b a = 1 := by
    by_contra h
    apply hn
    rw [← Q.self_orth hd hB]
    intro a ha b hb
    exact (bits _).resolve_right fun h1 => h ⟨a,ha,b,hb,h1⟩
  obtain ⟨a,ha,b,hb,h1⟩ := hex
  have hu : Q.q (a+b) = 1 := by
    rw [Q.polar, hA.1 a ha, hB.1 b hb, zero_add, zero_add, Q.sym, h1]
  have hb1 : Q.b (a+b) b = 1 := by
    rw [map_add, LinearMap.add_apply, Q.alt, add_zero, Q.sym, h1]
  have hmem : b ∈ Q.swing (a+b) A ⊓ B := by
    refine ⟨(Q.mem_swing _ _ _).mpr ?_,hb⟩
    rwa [Q.turn_apply, hb1, one_smul, add_left_comm, twice, add_zero]
  have hcap := Q.cap_eq (Q.swing_maximal hu hA).1 hB.1 hmem hb1
  rw [Q.swing_invol] at hcap
  exact ⟨a+b,hu,by rw [hcap]; exact Q.cut_rank _ hmem hb1⟩

theorem one_cost (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B)
    (us : List X) (hv : ∀ u ∈ us, Q.q u = 1) :
    finrank F ↥(Q.follow A us ⊓ B) ≤ finrank F ↥(A ⊓ B) + us.length := by
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    have ht : ∀ v ∈ us, Q.q v = 1 := fun v h => hv v (List.mem_cons_of_mem u h)
    have hm := (Q.parity hd hA hB us ht).1
    have hi := ih ht
    rw [follow, List.length_cons]
    rcases Q.gap hd hm hB (hv u (List.mem_cons_self ..)) with h|h <;> omega

theorem exact_cost (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B) :
    ∃ us : List X, (∀ u ∈ us, Q.q u = 1) ∧ Q.follow A us = B ∧
      us.length + finrank F ↥(A ⊓ B) = d := by
  have hle := (Submodule.finrank_mono (show A ⊓ B ≤ A from inf_le_left)).trans hA.2.le
  suffices hall : ∀ n : ℕ, ∀ A : Submodule F X, Q.Maximal d A →
      n + finrank F ↥(A ⊓ B) = d →
      ∃ us : List X, (∀ u ∈ us, Q.q u = 1) ∧ Q.follow A us = B ∧ us.length = n by
    obtain ⟨us,hv,hf,hl⟩ := hall (d-finrank F ↥(A ⊓ B)) A hA (by omega)
    exact ⟨us,hv,hf,by omega⟩
  intro n
  induction n with
  | zero =>
    intro M hm hi
    have he : M ⊓ B = M := Submodule.eq_of_le_of_finrank_le inf_le_left
      (by rw [hm.2]; omega)
    have hf : M ⊓ B = B := Submodule.eq_of_le_of_finrank_le inf_le_right
      (by rw [hB.2]; omega)
    exact ⟨[], by simp, he.symm.trans hf, rfl⟩
  | succ n ih =>
    intro M hm hi
    have hne : M ≠ B := by
      intro h
      rw [h, inf_idem, hB.2] at hi
      omega
    obtain ⟨u,hu,hl⟩ := Q.toward hd hm hB hne
    obtain ⟨us,hv,hf,hn⟩ := ih _ (Q.swing_maximal hu hm) (by omega)
    refine ⟨us ++ [u],?_,?_,by simp [hn]⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact hv x h
      · rwa [List.mem_singleton.mp h]
    · rwa [Q.follow_snoc]

theorem distance (hd : finrank F X = 2*d) {A B : Submodule F X}
    (hA : Q.Maximal d A) (hB : Q.Maximal d B) :
    (∃ us : List X, (∀ u ∈ us, Q.q u = 1) ∧ Q.follow A us = B ∧
      us.length + finrank F ↥(A ⊓ B) = d) ∧
    (∀ us : List X, (∀ u ∈ us, Q.q u = 1) → Q.follow A us = B →
      ∃ k : ℕ, us.length + finrank F ↥(A ⊓ B) = d + 2*k) := by
  refine ⟨Q.exact_cost hd hA hB,?_⟩
  intro us hv hf
  have hl := Q.one_cost hd hA hB us hv
  have hp := (Q.parity hd hA hB us hv).2
  rw [hf, inf_idem, hB.2] at hl hp
  exact ⟨(us.length + finrank F ↥(A ⊓ B) - d) / 2,by omega⟩

end K3Marking.Form
