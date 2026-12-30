module

public import LogRank.EchoShift
public import LogRank.EchoPositive

/-! An arbitrary real direction can be chosen separately at each
row. Only its containing subspace is common to the family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


/-- The feasible directions of the cube at a binary vertex. -/
def inward (g : Y → Bool) (v : Y → ℝ) :=
  (∀ y, 0 < v y → g y = false) ∧ (∀ y, v y < 0 → g y = true)

variable [Fintype X] [Fintype Y]

def mobile (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) :=
  univ.filter fun i => ∃ v ∈ W, v ∈ space f ∧ v ≠ 0 ∧ inward (f i) v

omit [Fintype X] in
theorem parts (v : Y → ℝ) :
    (locus v).card ≤ (univ.filter fun y => 0 < v y).card +
      (univ.filter fun y => 0 < (-v) y).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro y hy
  rcases lt_or_gt_of_ne (mem_filter.mp hy).2 with hl | hl
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simpa using hl⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)

theorem split (hc : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    (W : Submodule ℝ (Y → ℝ)) :
    mobile f W ⊆ visible f W (2*(bitMatrix f).rank) false ∪
      visible f W (2*(bitMatrix f).rank) true := by
  intro i hi
  obtain ⟨v,hv,hv',hn,hp,hq⟩ := (mem_filter.mp hi).2
  have hh := support hc.swap ha (by rwa [swap_rank]) (exposed hv' hn)
  rw [swap_rank] at hh
  have h := hh.trans (Nat.mul_le_mul_right _ (parts v))
  rw [add_mul] at h
  by_cases he : Fintype.card Y ≤ (2*(bitMatrix f).rank) * (univ.filter fun y => 0 < v y).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,v,hv,he,hp⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,-v,W.neg_mem hv,?_,?_⟩)
  · rw [mul_assoc,mul_comm (bitMatrix f).rank] at he ⊢
    omega
  intro y hy
  exact hq y (by simpa using hy)

def fee (r k : ℕ) := 2 * price r (2*r) k

theorem cone (hc : Stable f d a) (ha : 0 < a) (hr : 2 ≤ (bitMatrix f).rank)
    {W : Submodule ℝ (Y → ℝ)} (hk : finrank ℝ W ≤ k) :
    (mobile f W).card * (bitMatrix f).rank^a ≤ fee (bitMatrix f).rank k * Fintype.card X := by
  have h := (card_le_card (split hc ha hr W)).trans (card_union_le ..)
  apply (Nat.mul_le_mul_right _ h).trans
  rw [add_mul]
  have hh := positive hc le_rfl hk (by positivity : 0 < 2*(bitMatrix f).rank)
  apply (Nat.add_le_add (hh false) (hh true)).trans
  rw [fee,two_mul (price _ _ _),add_mul]

end LogRank.Echo
