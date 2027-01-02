module

public import LogRank.OrioleTerminal

/-! Apply the run on an actual restriction of each input table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


private theorem lift_size {x y z b j : ℕ} (hx : x ≤ 2*y)
    (hy : y ≤ 2^(b^j)*z) (hb : b ≤ B) : x ≤ 2^(B^j+1)*z := by
  rw [pow_succ',mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ (hy.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hb _)))))

theorem Plan.blocks (h : Plan z₀ n p s B k c)
    (hi : Grade.RillCap.Inverse n) (hr : r+1 ≤ B^(capacity n*p)) :
    Asym.Blocks (B^(energy n+42)+1) (B^(energy n+42)+1) r := by
  intro X Y _ _ _ _ f hf
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed f) (by positivity) (Tuned.trace hf)
  have hU : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hV : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  let _ := hU.to_subtype
  let _ := hV.to_subtype
  let g := fun i : ↥U => fun j : ↥V => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hf
  have hg' := h.ready hi hg hr hp
  obtain ⟨S,T,c,hS,hT,he⟩ := hg'.rectangle hg
  rw [Fintype.card_coe] at hS hT
  refine ⟨ambient S,ambient T,c,?_,?_,?_⟩
  · rw [stable_ambient_card]
    exact lift_size hu hS le_rfl
  · rw [stable_ambient_card]
    exact lift_size hv hT le_rfl
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_ambient.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_ambient.mp hy
  exact he i hi j hj

end LogRank.Oriole
