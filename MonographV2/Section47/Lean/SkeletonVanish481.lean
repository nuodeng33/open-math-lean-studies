import Collapse481
import PointSupport481

/-! Relative vanishing in high degrees and generation in the last degree. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)
variable {X : Type} [TopologicalSpace X] [T1Space X]
variable {D : Set X} {d : ℕ} {Y T : ℕ → Set X}

theorem vanishes_through (h : Filtration481 D d Y T) (n j : ℕ)
    (hj : j ≤ d+1) (hn : j ≤ n) :
    ∃ i : D ⊆ Y j, vanishesIn R n i := by
  induction j with
  | zero =>
    rw [h.bottom]
    exact ⟨Subset.rfl, TopPair.isZero_singularHomology_ofInclusion_self
      (X := TopCat.of X) R D n⟩
  | succ k ih =>
    have hk := h.step k (Nat.le_of_succ_le_succ hj)
    obtain ⟨i, hi⟩ := ih (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hn)
    have hm := collapse_vanishes R n hk.below (Classical.choice hk.collapse)
    have ht := layer_support_zero R hk (Nat.ne_of_gt hn)
    exact ⟨(i.trans hk.below).trans sdiff_subset,
      vanishes_trans R (vanishes_trans R hi hm) ht⟩

theorem vanishes_above (h : Filtration481 D d Y T) (n : ℕ) (hn : d < n) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) D).singularHomology R n) := by
  have hb := vanishes_through R h n (d+1) le_rfl hn
  rw [h.top] at hb
  exact vanishes_whole R hb.choose hb.choose_spec

theorem punctured_top_vanishes (h : Filtration481 D d Y T) :
    ∃ i : D ⊆ (T d)ᶜ, vanishesIn R d i := by
  obtain ⟨i, hi⟩ := vanishes_through R h d d (Nat.le_succ _) le_rfl
  have ht := h.step d le_rfl
  have hg : Y (d+1) \ T d = (T d)ᶜ := by rw [h.top, compl_eq_univ_sdiff]
  have z : ∃ j : D ⊆ Y (d+1) \ T d, vanishesIn R d j :=
    ⟨i.trans ht.below, vanishes_trans R hi
      (collapse_vanishes R d ht.below (Classical.choice ht.collapse))⟩
  rw [hg] at z
  exact z

#print axioms vanishes_through
#print axioms vanishes_above
#print axioms punctured_top_vanishes
end MultiplicationBudget.DropUnion.Twisted481
