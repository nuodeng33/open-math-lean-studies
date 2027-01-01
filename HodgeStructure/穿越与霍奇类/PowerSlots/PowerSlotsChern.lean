import PowerSlotsTest

namespace PowerSlots

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p n k t : ℕ}

theorem complementary_count (d : ι → ℕ) (e : Fin k ↪ ι)
    (h : ∀ i, d (e i) = t+1) (m : ℕ)
    (hs : (∑ i, (m * d i)^p) = (Fintype.card ι+n) * (m*t)^p) :
    k * (m * (t+1))^p + ∑ i ∈ univ \ (univ.map e), (m * d i)^p =
       (Fintype.card ι+n) * (m*t)^p := by
  have he := sum_sdiff (subset_univ (univ.map e)) (f := fun i => (m*d i)^p)
  rw [add_comm, ← hs, ← he, sum_map]
  simp [h]

theorem subtract_slots {A : Type} [AddCommGroup A] (d : ι → ℕ) (e : Fin k ↪ ι)
    (h : ∀ i, d (e i) = t+1) (m : ℕ)
    (hs : (∑ i, (m * d i)^p) = (Fintype.card ι+n) * (m*t)^p)
    (H x : A) :
    ((Fintype.card ι+n) * (m*t)^p) • H -
      (((k * (m * (t+1))^p) • H - x) +
       (∑ i ∈ univ \ (univ.map e), (m * d i)^p) • H) = x := by
  rw [← complementary_count d e h m hs, add_smul, sub_add_eq_add_sub,
    sub_sub_cancel]

end PowerSlots
