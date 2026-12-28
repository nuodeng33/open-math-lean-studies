module

public import StructureCompetition.SignedGluing.FifthRoot

/-!
# Translation invariance and the sign of any octic

SIGNED-GLUING.md (1). Divide by the actual leading coefficient,
including when it is negative. The sign is read before centering.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem quintic_shift (a b c d e t : ℝ) :
    quintic (a+8*t) (b+7*a*t+28*t^2)
      (c+6*b*t+21*a*t^2+56*t^3) (d+5*c*t+15*b*t^2+35*a*t^3+70*t^4)
      (e+4*d*t+10*c*t^2+20*b*t^3+35*a*t^4+56*t^5) = quintic a b c d e := by
  unfold quintic
  ring

theorem translated_root {g : ℝ[X]} (hd : g.natDegree ≤ 8) (ht : g.coeff 8 = 1) (a : ℝ) :
    doubleResidue (taylor a g) = doubleResidue g := by
  rw [fifth_row,fifth_row]
  simp only [translated_row hd]
  norm_num [Finset.sum_range_succ,Nat.choose,ht]
  convert quintic_shift (g.coeff 7) (g.coeff 6) (g.coeff 5) (g.coeff 4) (g.coeff 3) a
    using 2

def testResidue (g : ℝ[X]) := doubleResidue (monicAt 8 g)

theorem test_residue {P : Prefix} {g : ℝ[X]} (hg : g-P.H ∈ early) :
    testResidue g = residue P := by
  have h₈ : g.coeff 8 = 1 := (old_octic hg).1.2
  rw [testResidue,monicAt,h₈,inv_one,map_one,one_mul,octic_residue hg]

end
end StructureCompetition.SignedGluing
