module

public import StructureCompetition.PrefixFamilies.LastRows

/-! PREFIX-CONTACT §2. At degree eleven, four evaluations suffice to avoid the cubic obstruction. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

def gainEleven (θ : Parameters) (Y : ℝ[X]) (A : ℝ) :=
  let H := θ.u*A + θ.v
  let a := Y.coeff 10 - A
  let b := Y.coeff 9 - a*A - H
  let r := θ.u*b + θ.v*a + θ.w
  let C := Y.coeff 8 - a*H - b*A - r
  C - θ.u*H - θ.v*A - θ.w

theorem gain_eleven (θ : Parameters) (Y : ℝ[X]) : ∃ A, gainEleven θ Y A ≠ 0 := by
  have dif : gainEleven θ Y 3 - 3*gainEleven θ Y 2 + 3*gainEleven θ Y 1 -
      gainEleven θ Y 0 = -6 := by
    simp only [gainEleven]
    ring
  by_contra! zero
  rw [zero,zero,zero,zero] at dif
  norm_num at dif

theorem exact_eleven (θ : Parameters) {Y : ℝ[X]} (deg : Y.natDegree = 11) (mon : Y.Monic) :
    runs θ 1 Y := by
  obtain ⟨A,hn⟩ := gain_eleven θ Y
  let H := θ.u*A + θ.v
  let a := Y.coeff 10 - A
  let b := Y.coeff 9 - a*A - H
  let r := θ.u*b + θ.v*a + θ.w
  let C := Y.coeff 8 - a*H - b*A - r
  let x : Arm := ⟨1,a,b,r,0,0⟩
  let y : Arm := ⟨0,1,A,H,C,0⟩
  refine last_rows (x := x) (y := y) ?_ ?_ rfl (by omega)
    (coeff_eq_zero_of_natDegree_lt (by omega)) ?_ ?_ ?_ ?_ ?_
  · simp [Arm.inSpace,x,r]
  · simp [Arm.inSpace,y,H]
  · simp [x,y,←deg,mon.coeff_natDegree]
  · simp [x,y,a]
  · simp only [x,y,b]
    ring
  · simp only [x,y,C]
    ring
  · simpa only [x,y,Arm.gain,zero_mul,sub_zero,mul_one,gainEleven,C,H,a,b,r] using hn

end
end StructureCompetition.PrefixFamilies
