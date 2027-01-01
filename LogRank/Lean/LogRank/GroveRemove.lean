module

public import LogRank.GroveCut

/-! Deleting one exceptional set for each position in a tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


def SeparatedTail (U : Finset X) (x : X → H → ℝ) (η ε : ℝ) : Prop :=
  (∀ i ∈ U, en (x i) ≤ 1) ∧
  ∀ i ∈ U, ((U.filter fun j => η < |x j ⬝ᵥ x i|).card:ℝ) ≤ ε

theorem remove (h : SeparatedTail U x η ε) (hV : V ⊆ U)
    {i : ℕ → X} (hi : Uses V m i) :
    ∃ W ⊆ V, (V.card:ℝ) - W.card ≤ m * ε ∧
      ∀ j : ℕ → X, Uses W m j → ∀ l < m, |x (j l) ⬝ᵥ x (i l)| ≤ η := by
  let D := fun l => U.filter fun j => η < |x j ⬝ᵥ x (i l)|
  let S := (range m).biUnion D
  have hs : (S.card:ℝ) ≤ m * ε := by
    refine (Nat.cast_le.mpr (card_biUnion_le (s := range m) (t := D))).trans ?_
    rw [Nat.cast_sum]
    have hh := sum_le_sum (s := range m) (f := fun l => ((D l).card:ℝ))
      (g := fun _ => ε) (fun l hl => h.2 (i l) (hV (hi l (mem_range.mp hl))))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hh
  refine ⟨V \ S,sdiff_subset,?_,?_⟩
  · have hc : (V \ S).card + (V ∩ S).card = V.card := card_sdiff_add_card_inter V S
    have h₀ : (V.card:ℝ) ≤ S.card + ((V \ S).card:ℝ) := by
      exact_mod_cast show V.card ≤ S.card + (V \ S).card by
        have he : (V ∩ S).card ≤ S.card := card_le_card inter_subset_right
        omega
    exact (sub_le_iff_le_add.mpr h₀).trans hs
  · intro j hj l hl
    obtain ⟨hv,hn⟩ := mem_sdiff.mp (hj l hl)
    exact le_of_not_gt fun hh => hn (mem_biUnion.mpr
      ⟨l,mem_range.mpr hl,mem_filter.mpr ⟨hV hv,hh⟩⟩)

end LogRank.Grove
