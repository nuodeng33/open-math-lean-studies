module

public import TensorFrontiers.TR10.HighDegree.Transport

/-! Counting independent dimensions lost when slots are removed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {m : Family d n r} {x : Config d n} {I J : Finset (Fin d)}
  {P : Plane r} {i : Fin d}

def gap (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) (i : Fin d) : ℕ :=
  finrank ℂ (dirs m x I) - finrank ℂ (dirs m x (I.erase i))

/-- The set of slots is inclusion-minimal among those attaining full rank.
Minimality is across every possible choice of the evaluation point. -/
structure Minimal (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) : Prop
    extends Large m x I where
  strict : ∀ i ∈ I, ∀ y, ¬ Large m y (I.erase i)

theorem Minimal.gap_pos (h : Minimal m x I) (hi : i ∈ I) :
    0 < gap m x I i := by
  apply Nat.sub_pos_of_lt
  by_contra! hh
  exact h.strict i hi x ⟨h.nz, fun y hy => (h.bound y hy).trans hh⟩

theorem step_cost {W : Finset (Fin d) → Plane r}
    (hW : Monotone W)
    (hu : ∀ s t, W (s ∪ t) = W s ⊔ W t)
    (hJ : insert i J ⊆ I) (hi : i ∉ J) :
    finrank ℂ (W I) - finrank ℂ (W (I.erase i)) + finrank ℂ (W J) ≤
      finrank ℂ (W (insert i J)) := by
  have he : (I.erase i) ∪ insert i J = I := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (erase_subset _ _) hJ
    intro t ht
    by_cases hti : t = i
    · simp [hti]
    exact mem_union.mpr (.inl (mem_erase.mpr ⟨hti, ht⟩))
  have hm : W J ≤ W (I.erase i) ⊓ W (insert i J) := by
    refine le_inf (hW ?_) (hW (subset_insert _ _))
    intro t ht
    exact mem_erase.mpr ⟨fun e => hi (e ▸ ht), hJ (mem_insert_of_mem ht)⟩
  have h1 := Submodule.finrank_mono hm
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W (I.erase i)) (W (insert i J))
  rw [← hu, he] at h2
  have h3 := Submodule.finrank_mono (hW (show I.erase i ⊆ I from erase_subset _ _))
  omega

theorem sum_cost {W : Finset (Fin d) → Plane r}
    (hW : Monotone W)
    (hu : ∀ s t, W (s ∪ t) = W s ⊔ W t)
    (hJ : J ⊆ I) :
    (∑ i ∈ J, (finrank ℂ (W I) - finrank ℂ (W (I.erase i)))) + finrank ℂ (W ∅) ≤
      finrank ℂ (W J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have hstep := step_cost hW hu hJ hi
    have hprev := ih (Finset.Subset.trans (subset_insert _ _) hJ)
    rw [Finset.sum_insert hi, add_assoc]
    exact (Nat.add_le_add_left hprev _).trans hstep

theorem gap_bound (m : Family d n r) (x : Config d n) (I : Finset (Fin d))
    (hx : m x ≠ 0) :
    (∑ i ∈ I, gap m x I i) + 1 ≤ finrank ℂ (dirs m x I) := by
  have hw := sum_cost (W := dirs m x) (fun _ _ h => dirs_mono h) (dirs_union m x)
    (show I ⊆ I from le_rfl)
  rwa [dirs_empty, finrank_span_singleton hx] at hw

theorem Minimal.rank_bound (h : Minimal m x I) :
    I.card + 1 ≤ finrank ℂ (dirs m x I) := by
  have hle : I.card ≤ ∑ i ∈ I, gap m x I i := by
    simpa using (Finset.sum_le_sum (s := I) (f := fun _ => 1)
      (g := gap m x I) fun i hi => h.gap_pos hi)
  exact (Nat.add_le_add_right hle 1).trans (gap_bound m x I h.nz)

theorem Minimal.gap_each (h : Minimal m x I) (hi : i ∈ I) :
    gap m x I i + I.card ≤ finrank ℂ (dirs m x I) := by
  have hle : (I.erase i).card ≤ ∑ j ∈ I.erase i, gap m x I j := by
    simpa using (Finset.sum_le_sum (s := I.erase i) (f := fun _ => 1)
      (g := gap m x I) fun j hj => h.gap_pos (mem_erase.mp hj).2)
  have hsum := gap_bound m x I h.nz
  rw [← Finset.add_sum_erase _ _ hi] at hsum
  have he := Finset.card_erase_add_one hi
  omega

theorem missing_bound (hJ : J ⊆ I) (hP : P ≤ dirs m x I)
    (hm : ∀ i ∈ J, dirs m x (I.erase i) ⊔ P ≠ dirs m x I) :
    J.card + finrank ℂ P ≤ finrank ℂ (dirs m x I) := by
  let W (s : Finset (Fin d)) := dirs m x s ⊔ P
  have hW : Monotone W := fun _ _ h => sup_le_sup (dirs_mono h) le_rfl
  have hu (s t : Finset (Fin d)) : W (s ∪ t) = W s ⊔ W t := by
    unfold W
    rw [dirs_union]
    simp [sup_left_comm, sup_comm]
  have he : W I = dirs m x I := sup_eq_left.mpr hP
  have hs : J.card ≤ ∑ i ∈ J, (finrank ℂ (W I) - finrank ℂ (W (I.erase i))) := by
    rw [show J.card = ∑ _i ∈ J, (1 : ℕ) by simp]
    apply Finset.sum_le_sum
    intro i hi
    apply Nat.sub_pos_of_lt
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne (hW (erase_subset _ _)) (by rw [he]; exact hm i hi)
  have h0 : P ≤ W ∅ := le_sup_right
  have hh := (Nat.add_le_add hs (Submodule.finrank_mono h0)).trans
    ((sum_cost hW hu hJ).trans (Submodule.finrank_mono (hW hJ)))
  rwa [he] at hh

end TensorFrontiers.TR10.HighDegree
