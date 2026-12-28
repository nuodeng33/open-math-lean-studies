module

public import TerminalTests.Open

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open scoped BigOperators
variable {r : ℕ} {S : Type} {Y : S → ℕ}
    {F : Finset (Fin r)} {U V : Fin r → Finset (Fin r)} {i j : Fin r}
variable [Fintype S] [Nonempty S] {ρ w : ℝ}

/-- Each lost difference has all eight quarters marked.
The test is unaffected by the values revealed in other pairs. -/
theorem arbitrary (hu : ∀ i, U i ⊆ F) (hv : ∀ i, V i ⊆ F)
    (cap : ∀ a, Packing.atom Y a ≤ ρ) (pos : 0 ≤ ρ) (cost : 1 ≤ ρ*w^8) (ww : 1 ≤ w) :
    Resilient Y (fun z : Coordinates r → ℕ => succeeds F U V (pairs (pairs z)))
      (ρ^(r-F.card)) w := by
  refine ⟨by positivity,fun _ => bit_nonneg _,?_⟩
  intro B g
  let L := fresh F B
  let T := (univ \ F) \ L
  have bound : (𝔼 x, bit (∀ i ∈ L, clause Y B g U V i x)) ≤ ρ^L.card := by
    apply pinned _ cap pos
    intro i hi
    obtain ⟨mem,q,off⟩ := mem_filter.mp hi
    have no := (mem_sdiff.mp mem).2
    exact ⟨position i q,determines (hu _) (hv _) no off,
      fun j _ ne => stable (hu _) (hv _) no ne⟩
  apply le_trans (b := (𝔼 x, bit (∀ i ∈ L, clause Y B g U V i x)))
    (Packing.avg_mono fun _ => bit_mono (fun h i hi => h i (mem_sdiff.mp (mem_filter.mp hi).1).2))
  apply bound.trans
  have total : L.card+T.card = r-F.card := by
    rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card (show L ⊆ _ from filter_subset ..),
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  apply (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := T.card) cost)).trans
  rw [mul_pow,←mul_assoc,←pow_add,total,←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ww (paid F B)) (by positivity)

end
end MultiplicationBudget.TerminalTests
