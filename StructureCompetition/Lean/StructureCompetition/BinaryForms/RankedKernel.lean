module

public import StructureCompetition.BinaryForms.GridSpacing

/-! Uniform lower bound for sums of increasing functions of the projective distance to the perpendicular. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {ι : Type*} {D : ℕ} {T U : Finset ι} {L s : ι → ℝ}

def meshSum (D M : ℕ) (f : ℝ → ℝ) :=
  ∑ j∈Finset.range (M-2), f ((j+1:ℝ)*step (2*D))

theorem PackedIntervals.farthest (h : PackedIntervals D T L) (γ : ℝ)
    (hu : U⊆T) (hn : 2≤U.card) (hs : ∀ i∈U, s i∈Ioo (L i) (L i+step D)) :
    ∃ i∈U, ((U.card-2:ℕ):ℝ)*step (2*D)≤centerDist γ (s i) := by
  have hi : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hj,hk⟩ := Finset.exists_max_image U (fun i => centerDist γ (s i)) hi
  have hh := h.center_count γ hu hi hs _ hk
  have hd := h.positive
  refine ⟨i,hj,?_⟩
  rw [step,←mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_sub hn]
  push_cast
  linarith only [hh]

theorem PackedIntervals.mesh (h : PackedIntervals D T L) (γ : ℝ)
    (hu : U⊆T) (hs : ∀ i∈U, s i∈Ioo (L i) (L i+step D))
    (f : ℝ → ℝ) (hn : ∀ x∈Icc (0:ℝ) (π/2), 0≤f x)
    (hm : MonotoneOn f (Icc 0 (π/2))) :
    meshSum D U.card f≤∑ i∈U, f (centerDist γ (s i)) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : U.card≤2
    · rw [meshSum,Nat.sub_eq_zero_of_le he,Finset.range_zero,Finset.sum_empty]
      exact Finset.sum_nonneg (fun _ _ => hn _ (center_bounds _ _))
    obtain ⟨i,hi,hv⟩ := h.farthest γ hu (by omega) hs
    have hh := ih (U.erase i) (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hu)
      (fun _ hj => hs _ (Finset.mem_of_mem_erase hj))
    have hd := h.positive
    have ht := center_bounds γ (s i)
    have hl := hm (show ((U.card-2:ℕ):ℝ)*step (2*D)∈Icc (0:ℝ) (π/2) from
      ⟨mul_nonneg (Nat.cast_nonneg _) (step_positive (by omega)).le,hv.trans ht.2⟩) ht hv
    rw [meshSum,Finset.card_erase_of_mem hi,show U.card-1-2=U.card-3 by omega] at hh
    rw [meshSum,show U.card-2=U.card-3+1 by omega,Finset.sum_range_succ,
      ←Finset.sum_erase_add _ _ hi]
    rw [show U.card-2=U.card-3+1 by omega,Nat.cast_add,Nat.cast_one] at hl
    exact add_le_add hh hl

end
end StructureCompetition.BinaryForms
