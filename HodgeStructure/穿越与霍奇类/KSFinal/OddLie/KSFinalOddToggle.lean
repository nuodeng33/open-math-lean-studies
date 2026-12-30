import KSFinalOddSwap

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

variable [DecidableEq I]

def toggle (s t : Finset I) := (s \ t) ∪ (t \ s)

theorem mem_toggle {s t : Finset I} {i : I} :
    i∈toggle s t ↔ (i∈s ∧ i∉t) ∨ (i∈t ∧ i∉s) := by
  simp only [toggle,Finset.mem_union,Finset.mem_sdiff]

theorem toggle_cons (s t : Finset I) (i : I) :
    toggle (insert i s) t =
      if i∈t then (toggle s t).erase i else insert i (toggle s t) := by
  by_cases h : i∈t
  · rw [ite_eq_left h]
    ext j
    by_cases h' : j=i
    · subst j;simp [mem_toggle,h]
    simp [mem_toggle,h']
  rw [ite_eq_right h]
  ext j
  by_cases h' : j=i
  · subst j;simp [mem_toggle,h]
  simp [mem_toggle,h']

theorem toggle_letters (l : List I) (hl : l.Nodup) (t : Finset I) :
    propEq ((F.letters l).val * (F.word t).val)
      (F.word (toggle l.toFinset t)).val := by
  induction l with
  | nil =>
    simp only [Family.letters_nil,Units.val_one,one_mul,List.toFinset_nil,
      toggle,Finset.empty_sdiff,Finset.sdiff_empty,Finset.empty_union]
    exact propEq.refl _
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hm : i∉l.toFinset := fun h => hi (List.mem_toFinset.mp h)
    rw [F.letters_cons,mul_assoc,List.toFinset_cons,toggle_cons _ _ i]
    refine ((ih hn).mul_left _).trans ?_
    by_cases h : i∈t
    · rw [ite_eq_left h]
      exact erase_letter F _ _ (mem_toggle.mpr (Or.inr ⟨h,hm⟩))
    rw [ite_eq_right h]
    exact insert_letter F _ _ (by simp [mem_toggle,hm,h])

theorem toggle_word (s t : Finset I) :
    propEq ((F.word s).val * (F.word t).val) (F.word (toggle s t)).val := by
  have he := toggle_letters F _ s.nodup_toList t
  rw [Finset.toList_toFinset] at he
  exact he

theorem pair_word (i k : I) (h : i≠k) :
    propEq (F.E i * F.E k) (F.word {i,k}).val := by
  have he := shuffled F (List.toFinset_toList (show [i,k].Nodup by simp [h])).symm
  simp only [Family.letters_cons,Family.letters_nil,Units.val_one,mul_one,List.toFinset_cons,
    List.toFinset_nil] at he
  exact he

end OddLie
end
end KSFinal
