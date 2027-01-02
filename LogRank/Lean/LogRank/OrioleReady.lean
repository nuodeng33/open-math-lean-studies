module

public import LogRank.OrioleAlphabet

/-! Close the exact schedule and retain a low-energy active representation. -/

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


namespace Plan

variable (h : Plan z₀ n p s B k c) [Fintype Y] [Nonempty Y]
include h

theorem ready [Fintype X] (hi : Grade.RillCap.Inverse n)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^(capacity n*p))
    (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) : Ready n r B f := by
  have hsched := Run.schedule h.stage h.exactRoot h.toParameters.pos
  obtain ⟨d,z,hz⟩ := Oriole.start h hf hr hp le_rfl
  have hb := h.toParameters.lo
  have hh : r+1 ≤ B^k := hr.trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_right p (capacity_le n)).trans_eq h.count.symm))
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hh)
  have hj : duration n p ≤ rounds n*p := by
    unfold duration rounds
    have := h.many_steps
    ring_nf
    omega
  have hl := h.length hj
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ :=
    Oriole.iterate h hi hs hsched le_rfl hl hz
  rw [Nat.zero_add] at hen hW
  exact ⟨Ribbon.high h.toParameters,h.small_rank hh,Alphabet z',inferInstance,
    lastLength (duration n p) k,activeRows z',P,by omega,h.alphabet hj (hW.card hb hu),
    fun x => (active_rows_en z' x).trans ((WeightToll.forward hb _ _ _).trans
      ((hen x).trans (h.last hj))),h.marks hj hC,
    fun x y hy => active_represents (hrep x y hy).represents⟩

end Plan

end LogRank.Oriole
