module

public import RankCompetition.TR05.JetProgress

/-!
Include an empty list as a starting space for radial interpolation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q] (H : Chart K Q)
    (U : Submodule ℝ (Q → ℝ)) {q l d : ℕ}

omit [Fintype K] [Fintype Q] in
theorem window_empty (p : K → ℝ[X]) : window H U 0 0 p = U := by
  exact le_antisymm (window_le _ _ _ _ _ le_rfl (by simp) (by simp)) (old_window ..)

theorem gain_one (hq : 2*q ≤ l) (hd : d < Fintype.card Q)
    (p : K → ℝ[X]) (hp : d ≤ finrank ℝ (window H U q l p)) :
    ∃ f, d+1 ≤ finrank ℝ (window H U q (l+1) f) := by
  by_cases he : 0 < l
  · exact next_radial H U hq he hd p hp
  obtain rfl : l = 0 := by omega
  obtain rfl : q = 0 := by omega
  by_contra! h
  have hh (x : K → ℝ) : H.val x ∈ U := by
    let f := fun k => C (x k)
    rw [window_empty] at hp
    have hor : d ≤ finrank ℝ (window H U 0 0 f) := by rw [window_empty];exact hp
    have hw := window_member H U 0 0 f hor (Nat.le_of_lt_succ (h f))
    rw [window_empty] at hw
    have hy : term (basePoly H.mask f) 0 = H.val x := by
      funext z
      simp [basePoly,f,term,← map_prod,Chart.val,Chart.m]
    exact hy ▸ hw
  have hall := Submodule.span_le.mpr (Set.range_subset_iff.mpr hh)
  rw [H.spans] at hall
  have hm := h p
  rw [show window H U 0 1 p = ⊤ from top_le_iff.mp (hall.trans (old_window ..)),
    finrank_top,finrank_pi] at hm
  omega

end RankCompetition.TR05.Jet
