import PowerSlotsCounts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

namespace PowerSlots

/-- The multiplicity table is a genuine finite family with distinguished equal slots. -/
theorem degrees {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (k : ℕ) :
    ∃ (t : ℕ) (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (e : Fin k ↪ ι),
      0 < t ∧ (∀ i, t < d i) ∧ (∀ j, d (e j) = t+1) ∧
      ∀ m : ℕ, (∑ i, (m * d i)^p) = (Fintype.card ι+n) * (m*t)^p := by
  obtain ⟨M,D,L,hM,hD,hun⟩ := uniform_slots hp hn k
  let t := D * (L+1)
  have ht : L < t := by
    exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hD)
  obtain ⟨c,hc,he⟩ := hun t ht (dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := one_offset hp M
  let ι := Σ i : Slot p, Fin (c i)
  let e : Fin k ↪ ι :=
    ⟨fun j => ⟨a,j.castLE (hc a).le⟩, by
      intro i j h
      have h' := congrArg (fun z : ι => z.2.val) h
      exact Fin.ext h'⟩
  refine ⟨t, ι, inferInstance, fun i => t + positions M i.1, e,
    Nat.zero_le L |>.trans_lt ht, ?_, ?_, ?_⟩
  · exact fun i => Nat.lt_add_of_pos_right (positive_offsets hM i.1)
  · intro j
    change t + positions M a = t+1
    rw [ha]
  intro m
  simp [ι, Fintype.sum_sigma, Fintype.card_sigma, he]

end PowerSlots
