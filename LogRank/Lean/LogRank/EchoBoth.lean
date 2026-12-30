module

public import LogRank.EchoCaps

/-! The same exceptional rows suffice for all deep points, both
bits and arbitrary erasures chosen separately for each remaining row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}

variable [Fintype X] [Fintype Y] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

def side (g : Y → Bool) (w : Bool) (D : Finset Y) :=
  (univ.filter fun y => g y = w) \ D

theorem inside {u : Y → E} {x : X} {w : Bool}
    (hx : x ∉ frequent r f (scores u).range s (!w))
    (D : Finset Y) (hd : budget r s * D.card ≤ Fintype.card Y) :
    deep u s ⊆ hull u (side (f x) w D) := by
  intro c hc
  by_contra hn
  obtain ⟨v,hv,ht,hb⟩ := cap hc hn
  apply hx
  refine mem_filter.mpr ⟨mem_univ _,v,hv,ht,?_⟩
  apply le_trans _ hd
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hp,hq⟩ := mem_filter.mp hy
  have he : f x y = w := by
    cases ha : f x y <;> cases w <;> simp [ha] at hq ⊢
  by_contra hi
  exact (not_le.mpr (mem_filter.mp hp).2)
    (hb y (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hi⟩))

def loss (r s : ℕ) := 2 * charge r s s

theorem both [FiniteDimensional ℝ E] (hc : Stable f d a)
    (hr : (bitMatrix f).rank ≤ r) (u : Y → E) (hk : finrank ℝ E < s) :
    (deep u s).Nonempty ∧ ∃ A : Finset X,
      A.card*(bitMatrix f).rank^a ≤ loss r s * Fintype.card X ∧
      ∀ x ∉ A, ∀ w : Bool, ∀ D : Finset Y, budget r s*D.card ≤ Fintype.card Y →
        deep u s ⊆ hull u (side (f x) w D) := by
  let _ := hc.right
  let A := frequent r f (scores u).range s
  refine ⟨centre u hk,A false ∪ A true,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul]
    have hh := frequent_le hc hr ((score_rank u).trans hk) (Nat.zero_le _ |>.trans_lt hk)
    apply (Nat.add_le_add (hh false) (hh true)).trans
    rw [loss,two_mul (charge _ _ _),add_mul]
  intro x hx w D hd
  apply inside _ D hd
  intro h
  apply hx
  cases w
  · exact mem_union_right _ h
  · exact mem_union_left _ h

end LogRank.Echo
