module

public import TensorFrontiers.TR10.HighDegree.Binary

/-! Combining the count with the two-coordinate alternative at the boundary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n}

theorem Frame.thickness (F : Frame T r) (hd : d ≤ r) (hs : Symmetric T)
    (hnb : ¬ Binary T) (hceil : Ceiling F.m d)
    {x : Config d n} {I : Finset (Fin d)} (hx : Minimal F.m x I) :
    Generic (fun z => Fat F.m z I) := by
  have hb := hceil x hx.nz
  rw [← hx.toLarge.all] at hb
  have hr := hx.rank_bound
  have hgap : 0 < (Iᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hgap
  have ha : Available F h := available_of_large hx.toLarge (mem_compl.mp hh)
  apply generic_finite (s := (↑I : Set (Fin d))) (Finset.finite_toSet _)
  intro i hi
  let j : Fin r := ⟨0, by omega⟩
  let U := (anchor_exists F j i).some
  exact U.thick hs hnb ha (fun he => mem_compl.mp hh (he.symm ▸ hi))

/-- A geometric criterion in any format, for ranks at least the order.
The rank of the projective differential is one less than the dimension
used in the ceiling. -/
theorem Frame.boundary (F : Frame T r) (hd : 3 ≤ d) (hs : Symmetric T)
    (hr : d ≤ r) (hc : Ceiling F.m d) : SymBorder T r := by
  by_cases hb : Binary T
  · exact (Binary.symBorder (by omega) hb hs).mono hr
  exact F.symBorder_of_room hd hs (.inr ⟨hc, fun _ _ h => F.thickness hr hs hb hc h⟩)

/-- The diagonal threshold r = d, including all singular cases. -/
theorem boundary_range (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T d) :
    SymBorder T d := by
  obtain ⟨s, hds⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  subst d
  rcases border_chart (by omega) hT with h|⟨c, hc⟩
  · exact (strict_range hd hs (by omega) h).succ
  obtain ⟨F⟩ := frame_of_chart hc
  exact F.boundary hd hs le_rfl fun x _ => dirs_rank _ x _

end TensorFrontiers.TR10.HighDegree
