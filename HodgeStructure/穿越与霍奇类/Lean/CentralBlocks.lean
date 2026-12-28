import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite and numeric part of the central multidegree argument.
The comparison between varieties and these data is not an assumption
about the validity of the Hodge conjecture and is not formalized here. -/
set_option autoImplicit false
open Finset
namespace CentralBlocks

variable {ι : Type} [DecidableEq ι]

structure Projection (ι : Type) [DecidableEq ι] where
  rank : Finset ι → ℕ
  feasible : ∀ A, A.card ≤ rank A
  submod : ∀ A B, rank (A ∪ B) + rank (A ∩ B) ≤ rank A + rank B

variable {P : Projection ι}
def Tight (P : Projection ι) (I : Finset ι) := P.rank I = I.card

theorem closed {A B : Finset ι} (hA : Tight P A) (hB : Tight P B) :
    Tight P (A ∪ B) ∧ Tight P (A ∩ B) := by
  have a := P.submod A B
  have b := P.feasible (A ∪ B)
  have c := P.feasible (A ∩ B)
  have d := card_union_add_card_inter A B
  unfold Tight at *
  omega

/-- Adjacent entries in a maximal chain of tight sets. -/
structure Step (P : Projection ι) (A B : Finset ι) : Prop where
  left : Tight P A
  right : Tight P B
  sub : A ⊆ B
  cover : ∀ X, Tight P X → A ⊆ X → X ⊆ B → X=A ∨ X=B

def Together (P : Projection ι) (i j : ι) : Prop :=
  ∀ X, Tight P X → (i ∈ X ↔ j ∈ X)

theorem cut_step {A B X : Finset ι} (s : Step P A B) (h : Tight P X) :
    A ∪ (B ∩ X) = A ∨ A ∪ (B ∩ X) = B := by
  refine s.cover _ (closed s.left (closed s.right h).2).1 subset_union_left ?_
  exact union_subset s.sub inter_subset_left

theorem same_block {A B : Finset ι} {i j : ι} (s : Step P A B)
    (hi : i ∈ B \ A) (hj : j ∈ B \ A) : Together P i j := by
  obtain ⟨ib,ia⟩ := mem_sdiff.mp hi
  obtain ⟨jb,ja⟩ := mem_sdiff.mp hj
  intro X h
  rcases cut_step s h with eq|eq
  · have f (k : ι) (kb : k ∈ B) (ka : k ∉ A) (kx : k ∈ X) : False := by
      apply ka
      rw [← eq]
      exact mem_union_right A (mem_inter.mpr ⟨kb,kx⟩)
    exact ⟨fun t => (f i ib ia t).elim,fun t => (f j jb ja t).elim⟩
  · have f (k : ι) (kb : k ∈ B) (ka : k ∉ A) : k ∈ X := by
      have ku : k ∈ A ∪ (B ∩ X) := by rw [eq]; exact kb
      exact (mem_inter.mp ((mem_union.mp ku).resolve_left ka)).2
    exact ⟨fun _ => f j jb ja,fun _ => f i ib ia⟩

theorem unique_step {A B C D : Finset ι} {i : ι} (s : Step P A B) (t : Step P C D)
    (hi : i ∈ B \ A) (hj : i ∈ D \ C) : B \ A = D \ C := by
  have includeStep {L U X Y : Finset ι} (s' : Step P L U) (t' : Step P X Y)
      (h : i ∈ U \ L) (k : i ∈ Y \ X) : U \ L ⊆ Y \ X := by
    intro j hj'
    have e := same_block s' h hj'
    obtain ⟨iy,ix⟩ := mem_sdiff.mp k
    exact mem_sdiff.mpr ⟨(e Y t'.right).mp iy, fun kx => ix ((e X t'.left).mpr kx)⟩
  exact Subset.antisymm (includeStep s t hi hj) (includeStep t s hj hi)

/-- The only possible cuts with ratio greater than 9 out of 21 slots. -/
theorem middle (k e : ℕ) (hk : k ≤ 21) (he : 1 ≤ e) :
    9*e < min k (21-k) ↔ e=1 ∧ (k=10 ∨ k=11) := by omega

theorem rank_log_bound {α : Type} (s : Finset α) (g r j : α → ℝ) (c M : ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hc : 0 ≤ c)
    (hr : ∀ i ∈ s, j i ≤ c*r i)
    (hM : ∑ i ∈ s, g i * r i ≤ M) :
    ∑ i ∈ s, g i * j i ≤ c*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hc)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hr i hi) (hg i hi)

theorem restore {α : Type} (s : Finset α) (m inverse : α → ℝ) (M b : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hb : 0 ≤ b)
    (hi : ∀ i ∈ s, inverse i ≤ b)
    (ht : ∑ i ∈ s, m i ≤ M) :
    ∑ i ∈ s, m i * inverse i ≤ M*b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hi i h) (hm i h)

end CentralBlocks
