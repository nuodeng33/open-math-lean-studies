module

public import RankCompetition.TR05.JetEscape

/-!
The exact rank-growth range for appending value coefficients after a fixed angular test.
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

theorem next_radial (hq : 2*q ≤ l) (hl : 0 < l) (hd : d < Fintype.card Q)
    (p : K → ℝ[X]) (hp : d ≤ finrank ℝ (window H U q l p)) :
    ∃ f, d+1 ≤ finrank ℝ (window H U q (l+1) f) := by
  by_contra! h
  have hw (f) : finrank ℝ (window H U q (l+1) f) ≤ d := Nat.le_of_lt_succ (h f)
  have hits (x : K → ℝ) : H.val x ∈ window H U q l p := by
    obtain ⟨f,he,hf⟩ := escape H U q l p x (by omega)
    have hr := hp.trans (Submodule.finrank_mono he)
    have heq := Submodule.eq_of_le_of_finrank_le he ((bounded_window H U q l f hw).trans hp)
    rw [heq,← hf]
    exact frozen_window H U q l f hq hl hr hw
  have hall := Submodule.span_le.mpr (Set.range_subset_iff.mpr hits)
  rw [H.spans] at hall
  have hh := bounded_window H U q l p hw
  rw [top_le_iff.mp hall,finrank_top,finrank_pi] at hh
  omega

/-- Once the values through order 2q−1 and all angular coefficients
through order q−1 have been tested, any longer list of values has the
expected further rank growth, up to the ambient dimension. -/
theorem extend_radial (hq : 2*q ≤ l) (hl : 0 < l)
    (p : K → ℝ[X]) (hp : d ≤ finrank ℝ (window H U q l p))
    (n : ℕ) (hd : d+n ≤ Fintype.card Q) :
    ∃ f, d+n ≤ finrank ℝ (window H U q (l+n) f) := by
  induction n with
  | zero => exact ⟨p,hp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    exact next_radial H U (l:=l+n) (d:=d+n) (q:=q) (by omega) (by omega) (by omega) f hf

end RankCompetition.TR05.Jet
