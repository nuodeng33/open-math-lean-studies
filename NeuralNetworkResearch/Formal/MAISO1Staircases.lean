import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

/-!
The finite maximum in the O1 staircase argument, abstracted from the
arithmetical construction of the witnesses. Each entry has an activation
budget (reflection proof length) and a value (ordinary proof length).
-/

namespace MAIS.O1Staircases

def frontier {ι : Type*} (s : Finset ι) (entry value : ι → ℕ) (k : ℕ) : ℕ :=
  (s.filter (fun i => entry i ≤ k)).sup value

theorem frontier_mono {ι : Type*} (s : Finset ι) (entry value : ι → ℕ) :
    Monotone (frontier s entry value) := by
  intro a b hab
  unfold frontier
  exact Finset.sup_mono fun i hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans hab⟩

theorem strict_rise_has_entry {ι : Type*} {s : Finset ι} {entry value : ι → ℕ} {a b : ℕ}
    (h : frontier s entry value a < frontier s entry value b) :
    ∃ i ∈ s, a < entry i ∧ entry i ≤ b := by
  obtain ⟨i, hi, hv⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨his, hib⟩ := Finset.mem_filter.mp hi
  refine ⟨i, his, lt_of_not_ge ?_, hib⟩
  intro hia
  exact (not_lt_of_ge (Finset.le_sup (f := value) (Finset.mem_filter.mpr ⟨his, hia⟩))) hv

/-- There are at most as many one-step rises as entries in the finite table. -/
theorem strict_rise_count_le {ι : Type*} (s : Finset ι) (entry value : ι → ℕ) (limit : ℕ) :
    ((Finset.range limit).filter (fun k =>
      frontier s entry value k < frontier s entry value (k + 1))).card ≤ s.card := by
  classical
  let rises := (Finset.range limit).filter (fun k =>
      frontier s entry value k < frontier s entry value (k + 1))
  have hw (k : rises) : ∃ i : s, entry i = k.val + 1 := by
    obtain ⟨i, hi, hlo, hhi⟩ := strict_rise_has_entry (Finset.mem_filter.mp k.property).2
    exact ⟨⟨i, hi⟩, le_antisymm hhi (Nat.succ_le_of_lt hlo)⟩
  choose pick hp using hw
  have hcard := Fintype.card_le_of_injective pick (fun x y hxy => by
    apply Subtype.ext
    have he : entry (pick x).val = entry (pick y).val :=
      congrArg (fun i : s => entry i.val) hxy
    rw [hp x, hp y] at he
    exact Nat.add_right_cancel he)
  simpa [rises] using hcard

/-- Any more than `s.card` adjacent budget intervals include a flat interval. -/
theorem exists_flat_interval {ι : Type*} (s : Finset ι) (entry value : ι → ℕ)
    {m : ℕ} (hm : s.card < m) {z : ℕ → ℕ} (hz : Monotone z) :
    ∃ j < m, frontier s entry value (z j) = frontier s entry value (z (j + 1)) := by
  classical
  by_contra! hn
  have hw (j : Fin m) : ∃ i : s, z j.val < entry i ∧ entry i ≤ z (j.val + 1) := by
    have hlt := lt_of_le_of_ne
      (frontier_mono s entry value (hz (Nat.le_succ j.val))) (hn j.val j.isLt)
    obtain ⟨i, hi, hlo, hhi⟩ := strict_rise_has_entry hlt
    exact ⟨⟨i, hi⟩, hlo, hhi⟩
  choose pick hp using hw
  have hsep {x y : Fin m} (hxy : x < y) : pick x ≠ pick y := by
    intro he
    have hle := (hp x).2.trans (hz (Nat.succ_le_of_lt hxy))
    rw [he] at hle
    exact (not_le_of_gt (hp y).1) hle
  have hc := Fintype.card_le_of_injective pick (fun x y he => by
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hsep h he)
    · exact h
    · exact False.elim (hsep h he.symm))
  exact (not_le_of_gt hm) (by simpa using hc)

#print axioms frontier_mono
#print axioms strict_rise_has_entry
#print axioms strict_rise_count_le
#print axioms exists_flat_interval

end MAIS.O1Staircases
