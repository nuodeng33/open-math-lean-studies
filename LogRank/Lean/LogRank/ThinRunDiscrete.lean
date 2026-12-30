module

public import LogRank.ThinRunCut
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! An actual binary protocol at rank at most B^(29185712p) minus one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

private theorem grow {x y z : ℕ} (hx : x ≤ 2*y) (hy : y ≤ 2^n*z) :
    x ≤ 2^(n+1)*z := by
  rw [pow_succ',mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ hy)

theorem blocks (h : Settings p s B k c) (hL : Radix p B L) (hr : r+1 ≤ B^(29185712*p)) :
    Asym.Blocks (B^32756+1) (B^32756+1) r := by
  intro X Y _ _ _ _ f hf
  obtain ⟨U,V,hu,hv,hp⟩ := Volume.clip (Paths.signed f) (by positivity) (Tuned.trace hf)
  have hn : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hm : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  let _ := hn.to_subtype
  let _ := hm.to_subtype
  let g := fun i : ↥U => fun j : ↥V => f i j
  have hg : (commMatrix g).rank ≤ r :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hf
  obtain ⟨S,T,c,hS,hT,he⟩ := ThinRun.after_clip h hL hg hr hp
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

theorem discrete [Fintype X] [Fintype Y] (h : Settings p s B k c) (hL : Radix p B L)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(29185712*p)) :
    detCommComplexity f ≤ B^32760 := by
  obtain ⟨P,he,h₁,h₂,hd⟩ := Asym.Blocks.protocol (ThinRun.blocks h hL hr) hf
  apply Computes.cost_le
  have hc := rank_cap h (hr.trans (Nat.pow_le_pow_right (by have := h.toParameters.lo;omega)
    (by omega)))
  exact ⟨P,he,hd.trans ((Nat.add_le_add h₁ h₂).trans
    (Precision.protocol_bound (m := 32756) (n := 32756) (u := 32760)
      h.high hc le_rfl (by decide) (by decide)))⟩

end LogRank.ThinRun
