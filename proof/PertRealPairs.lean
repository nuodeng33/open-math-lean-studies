module

public import PertBridge
public import Separator

@[expose] public section
namespace Perturbed.Bridge
open StructureCompetition.SevenMarks Perturbed.Separator
theorem projected_pair_nonzero {x y : ℝ}
    (rx : Example.R true x=0) (ry : Example.R true y=0) (hne : x ≠ y) :
    redNormal 0 x * redNormal 1 y - redNormal 1 x * redNormal 0 y ≠ 0 := by
  have dx := den_ne rx
  have dy := den_ne ry
  have hh := separation (by rw [R_identity,rx,mul_zero]) (by rw [R_identity,ry,mul_zero]) hne
  have fac (t : ℝ) (ht : den t ≠ 0) (j : ℕ) :
      scaleU * (den t*trow 0 j t-J t*trow 3 j t) = (scaleU*den t)*redNormal j t := by
    unfold redNormal
    field_simp
  intro h
  apply hh
  rw [U_identity,V_identity,U_identity,V_identity,fac x dx,fac y dy,fac x dx,fac y dy]
  linear_combination ((scaleU*den x)*(scaleU*den y))*h
#print axioms projected_pair_nonzero
end Perturbed.Bridge
