import JetLengthBasis

namespace JetLength

open Finset Module
variable {I B : Type} (K : Type) [Field K] [DecidableEq I] (s : B → Finset I) [Fintype B] [Fintype I]

theorem independent_price (a : B) :
    IsLeast {m | attain (axisLabels K s) m} (available s).card := by
  have h := price (axisLabels K s) a
  rw [profile_tab,finrank_span_eq_card (tab_indep K s),Fintype.card_coe] at h
  exact h

omit [Fintype B] in
theorem all_present :
    available (fun _ : Unit => (univ : Finset I)) = (univ : Finset I).powerset := by
  ext A
  rw [active_iff]
  simp

theorem simultaneous (I : Type) [DecidableEq I] [Fintype I] :
    IsLeast {m | attain (axisLabels K (fun _ : Unit => (univ : Finset I))) m}
      (2 ^ Fintype.card I) := by
  have h := independent_price K (fun _ : Unit => (univ : Finset I)) ()
  rw [all_present,card_powerset,card_univ] at h
  exact h

end JetLength
