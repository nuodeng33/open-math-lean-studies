import KSFinalFamily

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]


/-- Conjugation by the ordinary (not twisted) letters preserves even
    labels and complements odd labels. -/
def label (s : Finset I) : Finset I := if s.card % 2 = 0 then s else sᶜ

theorem label_involutive (hn : Fintype.card I % 2 = 0) : Function.Involutive (label (I := I)) := by
  intro s
  by_cases h : s.card % 2 = 0
  · simp [label,h]
  · have hc : (sᶜ : Finset I).card % 2 ≠ 0 := by
      rw [Finset.card_compl]
      have := Finset.card_le_univ s
      omega
    simp [label,h,hc]

def labelEquiv (hn : Fintype.card I % 2 = 0) : Equiv.Perm (Finset I) :=
  (label_involutive hn).toPerm

variable (F : Family K I A)

def letters (l : List I) : Aˣ := (l.map F.unit).prod

def word (s : Finset I) : Aˣ := F.letters s.toList

omit [DecidableEq I] [Fintype I] in
theorem letters_nil : F.letters [] = 1 := rfl

omit [DecidableEq I] [Fintype I] in
theorem letters_cons (i : I) (l : List I) :
    (F.letters (i :: l)).val = F.E i * (F.letters l).val := by
  simp only [letters,List.map_cons,List.prod_cons,Units.val_mul]
  rfl

omit [Fintype I] in
theorem letters_sign (i : I) (l : List I) (hl : l.Nodup) :
    F.τ i (F.letters l).val =
      if (l.length % 2 = 0 ↔ i ∈ l) then -(F.letters l).val else (F.letters l).val := by
  induction l with
  | nil => simp [letters_nil,F.τ_one]
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    have hm : ((j :: l).length % 2 = 0) ↔ ¬ (l.length % 2 = 0) := by
      rw [List.length_cons]
      omega
    rw [letters_cons,F.τ_mul,F.τ_letter,ih ht]
    simp only [hm]
    by_cases h : i = j
    · subst j
      by_cases he : l.length % 2 = 0 <;> simp [he,hj]
    · by_cases he : l.length % 2 = 0 <;> by_cases hl' : i ∈ l <;> simp [he,h,hl']

theorem word_sign (i : I) (s : Finset I) :
    F.τ i (F.word s).val = if i ∈ label s then -(F.word s).val else (F.word s).val := by
  rw [word, F.letters_sign i _ s.nodup_toList,Finset.length_toList]
  by_cases he : s.card % 2 = 0 <;> simp [label,he]

end Family
end
end KSFinal
