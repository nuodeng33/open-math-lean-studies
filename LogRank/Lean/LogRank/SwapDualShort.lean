module

public import LogRank.SwapDualClass

/-! An original short protocol supplies the one-sided test in every restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable {f : X → Y → Bool} [Fintype Y]

theorem short (hr : (commMatrix f).rank ≤ r) (hh : height r < h)
    (hf : Computes f m) (hm : m < h) : OneSide f h 2 h := by
  intro A B _ hB
  obtain ⟨U,hu,V,hv,h₁,h₂,w,hw⟩ :=
    large_block_of_covers (by positivity : 0 < 2^m)
      (hf.covers false) (hf.covers true) A B
  have he : 2^m+2^m ≤ 2^h := by
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hm
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hB.card_pos.trans_le h₂))).to_subtype
  let e : ↥U ↪ ↥A := ⟨fun i => ⟨i.val,hu i.property⟩,
    fun i j hij => Subtype.ext (congrArg (fun u : ↥A => u.val) hij)⟩
  refine ⟨V,hv,h₂.trans (Nat.mul_le_mul_right _ he),
    from_class ((rank_pullInputs f (fun i : ↥A => i.val) (fun y : ↥V => y.val)).trans hr)
      hh (U := univ.map e) ?_ ?_⟩
  · simpa only [card_map,card_univ,Fintype.card_coe] using h₁.trans (Nat.mul_le_mul_right _ he)
  intro i hi x hx y
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  obtain ⟨k,_,rfl⟩ := mem_map.mp hx
  exact (hw _ j.property _ y.property).trans (hw _ k.property _ y.property).symm

end LogRank.SwapDual
