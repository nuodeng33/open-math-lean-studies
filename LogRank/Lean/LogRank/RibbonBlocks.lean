module

public import LogRank.RibbonCut

/-! Return the common rectangle to the original table and pay one further bit on each side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

private theorem grow {x y z : ℕ} (hx : x ≤ 2*y) (hy : y ≤ 2^n*z) :
    x ≤ 2^(n+1)*z := by
  rw [pow_succ',mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ hy)

theorem blocks (h : Parameters k s B) (hk : 4 ≤ k) (hr : r+1 ≤ B^(191*k)) :
    Asym.Blocks (B^4791+1) (B^2265+1) r := by
  intro X Y _ _ _ _ f hf
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed f) (by positivity) (Tuned.trace hf)
  have hn : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hm : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  let _ := hn.to_subtype
  let _ := hm.to_subtype
  let g := fun i : ↥U => fun j : ↥V => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hf
  obtain ⟨S,T,c,hS,hT,he⟩ := after_clip h hk hg hr hp
  rw [Fintype.card_coe] at hS hT
  refine ⟨ambient S,ambient T,c,?_,?_,?_⟩
  · rw [stable_ambient_card]
    exact grow hu hS
  · rw [stable_ambient_card]
    exact grow hv hT
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_ambient.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_ambient.mp hy
  exact he i hi j hj

end LogRank.Ribbon
