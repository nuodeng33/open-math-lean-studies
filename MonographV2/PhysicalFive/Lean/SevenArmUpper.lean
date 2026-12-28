import SevenArmLower

/-! The four positive upper entries and the upper constant follow from
bilinearity and the two invertible systems in the registered arms. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm)
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 2800000

def pairForm (v x p q r s : ℝ) :=
  2*x*p*r + p*s/2 + q*r/2 + v*q*s/2

theorem pair_form (v x p q r s : ℝ) (hd : 1-4*v*x ≠ 0) :
    pairForm v x (solveK v x p q) (solveE v x p q) (solveK v x r s) (solveE v x r s) =
      (p*s+r*q-2*x*p*r-2*v*q*s)/(1-4*v*x) := by
  have h (a b c d : ℝ) (A : a + v*b = p) (B : 2*x*a + b/2 = q)
      (C : c + v*d = r) (D : 2*x*c + d/2 = s) :
      pairForm v x a b c d = (p*s+r*q-2*x*p*r-2*v*q*s)/(1-4*v*x) := by
    apply (eq_div_iff hd).mpr
    rw [← A,← B,← C,← D,pairForm]
    ring
  exact h _ _ _ _ (linear_arm _ _ _ _ hd).1 (linear_arm _ _ _ _ hd).2
    (linear_arm _ _ _ _ hd).1 (linear_arm _ _ _ _ hd).2

theorem unpack_36 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 36 =
      upperConstant (k^3) (k*n) e v Y z := by
  rw [Radial.arm_36]
  have a := pair_form v (-1-Y) (c0 v Y) (c1 v Y z) (d0 v) (d1 v Y) hd
  have b := pair_form v (-1-Y) (c0 v Y) (c1 v Y z) (c0 v Y) (c1 v Y z) hd
  norm_num [pairForm,c1,d1,c0,d0] at a b
  norm_num [armCore,physicalFrame,upperConstant]
  linear_combination k^3*a + k*n*b

theorem unpack_37 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 37 =
      upperPositive (k^3) (k*n) e v (-1-Y) z 0 := by
  rw [Radial.arm_37]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  obtain ⟨C,D⟩ := linear_arm v (-1-Y) (d0 v) (d1 v Y) hd
  norm_num [c1,d1,d0,c0] at A B C D
  norm_num [armCore,physicalFrame,upperPositive]
  linear_combination k^3*((-783751277/183184128)*A+(-671/516)*C+D)+2*k*n*((-671/516)*A+B)

theorem unpack_38 (k n e v Y z : ℝ) (hd : 1-4*v*(-1-Y) ≠ 0) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 38 =
      upperPositive (k^3) (k*n) e v (-1-Y) z 1 := by
  rw [Radial.arm_38]
  obtain ⟨A,B⟩ := linear_arm v (-1-Y) (c0 v Y) (c1 v Y z) hd
  obtain ⟨C,D⟩ := linear_arm v (-1-Y) (d0 v) (d1 v Y) hd
  norm_num [c1,d1,d0,c0] at A B C D
  norm_num [armCore,physicalFrame,upperPositive]
  linear_combination k^3*(-1/3)*C + 2*k*n*(-1/3)*A

theorem unpack_39 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 39 =
      upperPositive (k^3) (k*n) e v (-1-Y) z 2 := by
  rw [Radial.arm_39]
  norm_num [armCore,physicalFrame,upperPositive]
  ring

theorem unpack_40 (k n e v Y z : ℝ) :
    arm (physicalFrame k n e) (armCore k n v Y z) v 40 =
      upperPositive (k^3) (k*n) e v (-1-Y) z 3 := by
  rw [Radial.arm_40]
  norm_num [armCore,physicalFrame,upperPositive]
  ring

#print axioms unpack_36
#print axioms unpack_37
#print axioms unpack_38
#print axioms unpack_39
#print axioms unpack_40
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
