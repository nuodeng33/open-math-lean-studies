import JpScale

noncomputable section

open Finset Classical
namespace Jump

theorem descend {I : Type} {d cap : ℕ} {s : Finset I}
    (size : s.card ≤ cap) (ih : Rec d cap s.card) (w : I → Atom) (ok : Legal d s w) (hw : Vanishes s w) :
    Fill d cap (budget s.card) (∑ i ∈ s, (w i).cash) := by
  generalize n : ∑ i ∈ s, (w i).n = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k smaller =>
    by_cases h : ∀ i ∈ s, (w i).n = 1
    · have e := sum_congr (s₂:=s) rfl (fun i hi => Atom.cash_eq_mask (w i) (h i hi))
      unfold Vanishes at hw
      rw [e,hw]
      exact Fill.zero.inc (Nat.zero_le _)
    by_cases red : ∃ p : ℕ, p.Prime ∧ ∀ i ∈ s, p ∣ (w i).n
    · obtain ⟨p,pp,dv⟩ := red
      push Not at h
      obtain ⟨j,hj,_⟩ := h
      have lt := reduce_sum pp ok ⟨j,hj⟩
      rw [n] at lt
      exact smaller _ lt (fun i => reduce p (w i))
        (fun i hi => reduce_ok (w i) (ok i hi) (dv i hi))
        (reduce_zeros pp dv hw) rfl
    obtain ⟨p,M,v⟩ := pivot h red
    by_cases pr : Primitive s w
    · exact assemble size v hw ok pr ih
    · exact split_off ih ok hw pr

theorem total (d cap N : ℕ) (le : N ≤ cap+1) : Rec d cap N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    intro I s w lt
    exact descend (by omega) (ih s.card lt (by omega)) w

end Jump
