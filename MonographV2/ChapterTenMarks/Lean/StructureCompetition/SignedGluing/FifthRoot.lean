module

public import StructureCompetition.SignedGluing.SeriesRoot

/-!
# The fifth row of the formal square root

SIGNED-GLUING.md (1). Include noncentered monic octics prior to
any common input translation. The quantity read out is twice the residue.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def quintic (a b c d e : ℝ) :=
  e-(a*d+b*c)/2+3*(a^2*c+a*b^2)/8-5*a^3*b/16+7*a^5/128

def doubleResidue (g : ℝ[X]) := 2*PowerSeries.coeff 5 (rootSeries g)

theorem fifth_row (g : ℝ[X]) : doubleResidue g =
    quintic (g.coeff 7) (g.coeff 6) (g.coeff 5) (g.coeff 4) (g.coeff 3) := by
  rw [doubleResidue,rootSeries,PowerSeries.coeff_mk,quintic]
  have h₁ := root_step g 0
  have h₂ := root_step g 1
  have h₃ := root_step g 2
  have h₄ := root_step g 3
  have h₅ := root_step g 4
  norm_num [Finset.sum_range_succ,reversed_index] at h₁ h₂ h₃ h₄ h₅
  rw [h₅,h₄,h₃,h₂,h₁]
  ring

theorem centered_residue {g : ℝ[X]} (hc : g.coeff 7 = 0) :
    doubleResidue g = g.coeff 3-g.coeff 6*g.coeff 5/2 := by
  rw [fifth_row,quintic,hc]
  ring

theorem octic_residue {P : Prefix} {g : ℝ[X]} (hg : g-P.H ∈ early) :
    doubleResidue g = residue P := by
  obtain ⟨hu,hv,hw⟩ := octic_rows hg
  rw [centered_residue (old_octic hg).1.next,hu,hv,hw,residue_rows]

end
end StructureCompetition.SignedGluing
