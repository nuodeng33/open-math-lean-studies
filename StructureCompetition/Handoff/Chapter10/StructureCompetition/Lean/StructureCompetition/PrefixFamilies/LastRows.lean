module

public import StructureCompetition.PrefixFamilies.Rows

/-! PREFIX-CONTACT §2. Use the two linear coefficients for row seven and the cubic defect. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {θ : Parameters} {Y : ℝ[X]} {x y : Arm}

theorem last_rows (hx : x.inSpace θ) (hy : y.inSpace θ) (head : x.t = 1)
    (deg : Y.natDegree ≤ 12) (h₁₂ : Y.coeff 12 = y.t)
    (h₁₁ : Y.coeff 11 = y.a+x.a*y.t)
    (h₁₀ : Y.coeff 10 = y.b+x.a*y.a+x.b*y.t)
    (h₉ : Y.coeff 9 = y.r+x.a*y.b+x.b*y.a+x.r*y.t)
    (h₈ : Y.coeff 8 = y.c+x.a*y.r+x.b*y.b+x.r*y.a+x.c*y.t)
    (gain : y.gain θ-y.t*x.gain θ ≠ 0) :
    runs θ 1 Y := by
  let e := Y.coeff 7 - (x.a*y.c+x.b*y.r+x.r*y.b+x.c*y.a)
  let d := (missing θ Y + tailCost θ x y - e*x.gain θ)/(y.gain θ-y.t*x.gain θ)
  let D := e-d*y.t
  refine solve_rows (x := {x with d := d}) (y := {y with d := D})
    hx hy deg ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [head,one_mul]
  · simpa only [head,one_mul]
  · simpa only [head,one_mul]
  · simpa only [head,one_mul]
  · simpa only [head,one_mul]
  · change Y.coeff 7 = x.t*D+x.a*y.c+x.b*y.r+x.r*y.b+x.c*y.a+d*y.t
    rw [head]
    unfold D e
    ring
  change missing θ Y = d*y.gain θ + D*x.gain θ - tailCost θ x y
  have hd : d*(y.gain θ-y.t*x.gain θ) = missing θ Y + tailCost θ x y - e*x.gain θ :=
    div_mul_cancel₀ _ gain
  unfold D
  linear_combination -hd

theorem exact_ten (θ : Parameters) (deg : Y.natDegree = 10) (mon : Y.Monic) :
    runs θ 1 Y := by
  let a := Y.coeff 9 - θ.u
  let c := θ.u^2 + θ.v + 1
  let b := Y.coeff 8 - c - a*θ.u
  let x : Arm := ⟨1,a,b,θ.u*b+θ.v*a+θ.w,0,0⟩
  let y : Arm := ⟨0,0,1,θ.u,c,0⟩
  refine last_rows (x := x) (y := y) ?_ ?_ rfl (by omega)
    (coeff_eq_zero_of_natDegree_lt (by omega)) ?_ ?_ ?_ ?_ ?_
  · simp [Arm.inSpace,x]
  · simp [Arm.inSpace,y]
  · simp [x,y,coeff_eq_zero_of_natDegree_lt (show Y.natDegree < 11 by omega)]
  · simp [x,y,←deg,mon.coeff_natDegree]
  · simp [x,y,a]
  · simp only [x,y,b]
    ring
  · simp only [Arm.gain,x,y,c]
    intro h
    linarith

end
end StructureCompetition.PrefixFamilies
