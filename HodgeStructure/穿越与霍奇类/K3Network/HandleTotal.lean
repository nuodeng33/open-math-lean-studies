import HandleTriple

namespace Handle

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

namespace Entry

omit [Module K V] in
theorem relation {w v : V} (h : w - w + w - w + w - w + w - w + w - v = 0) :
    v = w := by
  apply Eq.symm
  rw [← sub_eq_zero]
  simpa only [sub_self, zero_add] using h

def lifted (P : Entry K V) : V :=
  P.t false + P.a (P.t true) + P.a (P.b (P.t false)) +
    P.a (P.b (P.a (P.t true)))

def Coherent (P Q R : Entry K V) : Prop :=
  (∀ i j x, P.entry i (R.entry j x) = R.entry j (P.entry i x)) ∧ P.tripleTest Q R

variable [NeZero (2:K)]

theorem pairwise {P Q R : Entry K V} (h : P.Coherent Q R) :
    P.center = Q.center ∧ R.center = Q.center := by
  obtain ⟨hp,hr⟩ := matching h.1 h.2
  exact ⟨by rw [← P.center_twice, ← Q.center_twice, hp],
    by rw [← R.center_twice, ← Q.center_twice, hr]⟩

theorem last (P Q R S T U W X Y Z : Entry K V)
    (a : P.Coherent Q R) (b : R.Coherent S T) (c : T.Coherent U W)
    (d : W.Coherent X Y)
    (h : P.lifted - Q.lifted + R.lifted - S.lifted + T.lifted -
      U.lifted + W.lifted - X.lifted + Y.lifted - Z.lifted = 0) :
    P.center = Y.center ∧ Q.center = Y.center ∧ R.center = Y.center ∧
      S.center = Y.center ∧ T.center = Y.center ∧ U.center = Y.center ∧
      W.center = Y.center ∧ X.center = Y.center ∧ Z.center = Y.center := by
  obtain ⟨e1,e2⟩ := pairwise a
  obtain ⟨e3,e4⟩ := pairwise b
  obtain ⟨e5,e6⟩ := pairwise c
  obtain ⟨e7,e8⟩ := pairwise d
  simp only [lifted, commutator, e1,←e2,e3,←e4,e5,←e6,e7,←e8,true_and] at h ⊢
  exact relation h

theorem coboundary (P : Entry K V) (w : V) (h : P.center = w) :
    ∀ i, P.t i = (1/2 : K) • w - P.entry i ((1/2 : K) • w) := by
  intro i
  rw [← h]
  exact P.gen i

theorem thirty_six (P Q R S T U W X Y Z : Entry K V)
    (a : P.Coherent Q R) (b : R.Coherent S T) (c : T.Coherent U W)
    (d : W.Coherent X Y)
    (h : P.lifted - Q.lifted + R.lifted - S.lifted + T.lifted -
      U.lifted + W.lifted - X.lifted + Y.lifted - Z.lifted = 0) :
    ∃ v : V, ∀ D ∈ [P,Q,R,S,T,U,W,X,Y,Z], ∀ i, D.t i = v - D.entry i v := by
  obtain ⟨ep,eq,er,es,et,eu,ew,ex,ez⟩ := last P Q R S T U W X Y Z a b c d h
  refine ⟨(1/2 : K) • Y.center, ?_⟩
  intro D hd
  apply coboundary
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ep
  · exact eq
  · exact er
  · exact es
  · exact et
  · exact eu
  · exact ew
  · exact ex
  · rfl
  · exact ez

theorem minimum (n : ℕ) (h : 18 * 2^20 ≤ n * 2^19) :
    36 ≤ n ∧ 18 * 2^20 = (36 : ℕ) * 2^19 := by omega

end Entry

end Handle
