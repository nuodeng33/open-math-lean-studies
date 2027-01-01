module

public import LogRank.PaneFlowReady

/-! Prepare the two empirical inputs of the prescribed-direction deletion argument. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K e : ℕ} {T : Finset Y} {v : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}

theorem Input.out_nonempty (h : Input K e T v Q) (hK : 2^256 ≤ K) : Nonempty Z := by
  obtain ⟨B,x,y,z,_,⟨i,hi⟩,_,_,_,_,_,hs⟩ := h.select hK
  have hu := hs i hi
  by_contra! he
  have hp := pos (big hK)
  simp only [value,dotProduct,Fintype.sum_empty] at hu
  exact (by positivity : 0 < 1/(K:ℝ)^1200).not_ge hu

theorem prepare (hK : 2^256 ≤ K) (he : e^8 ≤ K) (h : Input K e T v Q) :
    ∃ (H' L' : Type) (_ : Fintype H') (_ : Fintype L') (_ : Nonempty H') (_ : Nonempty L')
      (U : Finset Y) (x : Y → H' → ℝ) (y : Y → L' → ℝ) (z : Y → Z → ℝ)
      (Q' : Matrix Z (H' × L') ℝ) (s : ℝ), U ⊆ T ∧ Ready K e U x y z Q' s := by
  obtain ⟨U,hu,x,y,z,hs⟩ := h.selected hK he
  let A := spectrum x U
  let B := spectrum y U
  obtain ⟨j,r,V,hv,hn,hc,hf⟩ := Band.choose_group A B hs hK he h.left h.right
  obtain ⟨hh,hl,hg⟩ := Band.prepared A B j r hs hK h.left h.right h.out hv hn hc hf
  exact ⟨↥(Band.slice A j),↥(Band.slice B r),inferInstance,inferInstance,hh,hl,V,
    Band.normalized A j,Band.normalized B r,z,Band.both A B (Band.slice A j) (Band.slice B r) Q,
    rate K (Band.weight A j) (Band.weight B r),hv.trans hu,hg⟩

end LogRank.PaneFlow
