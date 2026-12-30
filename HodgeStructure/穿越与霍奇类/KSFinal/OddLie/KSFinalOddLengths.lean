import KSFinalOddExchange

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


variable [DecidableEq I]

theorem toggle_count (s t : Finset I) : (toggle s t).card+2*(s∩t).card=s.card+t.card := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro i h h'
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  have h := Finset.card_sdiff_add_card_inter s t
  have h' := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h'
  rw [toggle,Finset.card_union_of_disjoint hd]
  omega

variable [Fintype I]

theorem overlap (u v r : ℕ) (hu : r≤u) (hv : r≤v)
    (hn : u+v≤Fintype.card I + r) :
    ∃ s t : Finset I, s.card=u ∧ t.card=v ∧ (s∩t).card=r := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show u≤(Finset.univ : Finset I).card by rw [Finset.card_univ];omega)
  obtain ⟨a,ha,ha'⟩ := Finset.exists_subset_card_eq (show r≤s.card by omega)
  obtain ⟨b,hb,hb'⟩ := Finset.exists_subset_card_eq
    (show v-r≤sᶜ.card by rw [Finset.card_compl];omega)
  have hd : Disjoint a b := by
    rw [Finset.disjoint_left]
    exact fun _ hi hj => (Finset.mem_compl.mp (hb hj)) (ha hi)
  have he : s∩(a∪b)=a := by
    ext i
    rw [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hi,h|h⟩
      · exact h
      exact absurd hi (Finset.mem_compl.mp (hb h))
    exact fun hi => ⟨ha hi,Or.inl hi⟩
  exact ⟨s,a∪b,hs,by rw [Finset.card_union_of_disjoint hd];omega,by rw [he,ha']⟩

theorem new_level {Q : Submodule ℚ A} (hq : stable F Q) (hl : lieClosed Q)
    {u v : ℕ} (r k : ℕ) (hs : level F Q u) (ht : level F Q v)
    (he : v%2=0) (ho : r%2=1)
    (hu : r≤u) (hv : r≤v) (hn : u+v≤Fintype.card I+r)
    (hk : k+2*r=u+v) (he' : k%2=0) : level F Q k := by
  obtain ⟨s,t,hs',ht',hi⟩ := overlap u v r hu hv hn
  have hm := bracket_closed F hl (s:=s) (t:=t) (by omega) (by omega) (hs _ hs') (ht _ ht')
  have hw := toggle_count s t
  have hh : (toggle s t).card=k := by omega
  have hd := fill F hq (s:=toggle s t) (by omega) hm
  rw [hh] at hd
  exact hd

theorem length_two (hn : Fintype.card I%2=1)
    {Q : Submodule ℚ A} (hq : stable F Q) (hl : lieClosed Q)
    {k : ℕ} (hk : k%2=0) (hp : 0<k) (hc : k≤Fintype.card I)
    (h : level F Q k) : level F Q 2 := by
  exact new_level F hq hl (k-1) 2 h h hk (by omega)
    (by omega) (by omega) (by omega) (by omega) (by decide)

theorem length_six (hn : Fintype.card I%4=1)
    {Q : Submodule ℚ A} (hq : stable F Q) (hl : lieClosed Q)
    {k : ℕ} (hk : k%4=2) (hp : 2<k) (hc : k≤Fintype.card I)
    (h : level F Q k) : level F Q 6 := by
  exact new_level F hq hl (k-3) 6 h h (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by decide)

theorem induct_six (hn : Fintype.card I%4=1)
    {Q : Submodule ℚ A} (hq : stable F Q) (hl : lieClosed Q)
    (h2 : level F Q 2) (h6 : level F Q 6) : skew F ≤ Q := by
  apply words_le
  intro s hs
  have aux (k : ℕ) (hk : k%4=2) (hc : k≤Fintype.card I) : level F Q k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : k=2
      · rw [h];exact h2
      by_cases h' : k=6
      · rw [h'];exact h6
      have hp := ih (k-4) (by omega) (by omega) (by omega)
      exact new_level F hq hl 1 k h6 hp (by omega) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega)
  exact aux _ hs (Finset.card_le_univ s) _ rfl

end OddLie
end
end KSFinal
