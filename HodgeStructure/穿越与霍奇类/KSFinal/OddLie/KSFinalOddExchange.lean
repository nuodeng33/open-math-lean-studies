import KSFinalOddExtract

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

variable [DecidableEq I]

theorem exchange_card (s : Finset I) (i k : I) (hi : i∈s) (hk : k∉s) :
    (insert k (s.erase i)).card=s.card := by
  rw [Finset.card_insert_of_notMem (fun h => hk (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hi]

theorem propagate (P : Finset I → Prop) (s t : Finset I)
    (hst : t.card=s.card) (ha : P s)
    (step : ∀ u, u.card=s.card → P u →
      ∀ i k, i∈u → k∉u → P (insert k (u.erase i))) : P t := by
  have base (u : Finset I) (hc : u.card=s.card) (hu : u⊆t) (hp : P u) : P t := by
    rw [Finset.eq_of_subset_of_card_le hu (hst.trans hc.symm).le] at hp
    exact hp
  have aux (n : ℕ) : ∀ u, u.card=s.card → P u → (u \ t).card ≤ n → P t := by
    induction n with
    | zero =>
      intro u hc hp hh
      apply base u hc _ hp
      by_contra hn
      have hm := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hn)
      omega
    | succ n ih =>
      intro u hc hp hh
      by_cases hn : u⊆t
      · exact base u hc hn hp
      have hr : ¬ t⊆u := by
        intro h
        exact hn (Finset.eq_of_subset_of_card_le h (hc.trans hst.symm).le).symm.subset
      obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr hn
      obtain ⟨k,hk⟩ := Finset.sdiff_nonempty.mpr hr
      obtain ⟨hia,hib⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hka,hkb⟩ := Finset.mem_sdiff.mp hk
      refine ih (insert k (u.erase i))
        ((exchange_card u i k hia hkb).trans hc) (step u hc hp i k hia hkb) ?_
      have he : insert k (u.erase i) \ t = (u \ t).erase i := by
        ext l
        by_cases h : l=k
        · subst l;simp [hka]
        simp [h,and_assoc]
      rw [he]
      have he' := Finset.card_erase_add_one hi
      omega
  exact aux _ s rfl ha le_rfl


variable [Fintype I]

theorem swap_word {Q : Submodule ℚ A} (hq : stable F Q)
    (s : Finset I) (hs : s.card%2=0) (hm : (F.word s).val∈Q)
    (i k : I) (hi : i∈s) (hk : k∉s) : (F.word (insert k (s.erase i))).val∈Q := by
  have ne : i≠k := fun h => hk (h ▸ hi)
  have he : ({i,k} : Finset I) ∩ s={i} := by
    ext j
    by_cases h : j=i
    · subst j;simp [hi]
    by_cases h' : j=k
    · subst j;simp [hk,h]
    simp [h,h']
  have ht : toggle {i,k} s=insert k (s.erase i) := by
    ext j
    by_cases h : j=i
    · subst j;simp [mem_toggle,hi,ne]
    by_cases h' : j=k
    · subst j;simp [mem_toggle,hk]
    simp [mem_toggle,h,h']
  obtain ⟨c,hc,hv⟩ := pair_word F i k ne
  have hd := hq i k ne _ hm
  rw [hv,smul_mul_assoc,mul_smul_comm,← smul_sub] at hd
  rw [← ht]
  apply ((bracket_word F {i,k} s hs (by rw [he];simp)).mem Q).mp
  exact (propEq.mem ⟨_,hc,rfl⟩ Q).mp hd

def level (Q : Submodule ℚ A) (k : ℕ) :=
  ∀ t : Finset I, t.card=k → (F.word t).val∈Q

theorem fill {Q : Submodule ℚ A} (hq : stable F Q)
    {s : Finset I} (hs : s.card%2=0) (hm : (F.word s).val∈Q) :
    level F Q s.card := by
  intro t ht
  refine propagate (fun t => (F.word t).val∈Q) s t ht hm ?_
  exact fun u hu hm => swap_word F hq u (hu.symm ▸ hs) hm

omit [Fintype I] in
theorem level_two (Q : Submodule ℚ A) : level F Q 2 ↔ ∀ i k, i≠k → F.E i * F.E k∈Q := by
  constructor
  · intro h i k hi
    exact ((pair_word F i k hi).mem Q).mpr (h _ (by simp [hi]))
  intro h s hs
  obtain ⟨i,k,hi,rfl⟩ := Finset.card_eq_two.mp hs
  exact ((pair_word F i k hi).mem Q).mp (h i k hi)

end OddLie
end
end KSFinal
