module

public import StructureCompetition.PrefixFamilies.Eleven

/-! PREFIX-CONTACT §2. Prescribe a difference of one between the two quintic coefficients. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

theorem exact_twelve (θ : Parameters) {Y : ℝ[X]} (deg : Y.natDegree = 12) (mon : Y.Monic) :
    runs θ 1 Y := by
  let a := (Y.coeff 11 + 1)/2
  let A := a-1
  let total := Y.coeff 10-a*A
  let b := θ.u*total+θ.v*(a+A)+2*θ.w+a*total-Y.coeff 9
  let B := total-b
  let r := θ.u*b+θ.v*a+θ.w
  let H := θ.u*B+θ.v*A+θ.w
  let next := Y.coeff 8 - (a*H+b*B+r*A)
  let c := (next - θ.u*(H-r) - θ.v*(B-b) - θ.w*(A-a) - 1)/2
  let x : Arm := ⟨1,a,b,r,c,0⟩
  let y : Arm := ⟨1,A,B,H,next-c,0⟩
  refine last_rows (x := x) (y := y) ?_ ?_ rfl deg.le ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Arm.inSpace,x,r]
  · simp [Arm.inSpace,y,H]
  · rw [← deg]
    exact mon.coeff_natDegree
  · simp only [x,y,A,a]
    ring
  · simp only [x,y,B,total]
    ring
  · simp only [x,y,r,H,B,b,A]
    ring
  · simp only [x,y,next]
    ring
  · have value : y.gain θ - y.t*x.gain θ = 1 := by
      simp only [x,y,Arm.gain,c]
      ring
    exact value.trans_ne one_ne_zero

end
end StructureCompetition.PrefixFamilies
