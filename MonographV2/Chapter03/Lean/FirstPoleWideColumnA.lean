import FirstPoleFinite
import FirstPoleWideColumn
import FirstPoleInputs

/-! Scale the auxiliary parameter in the three original quotient equations and transfer the opposite factor to its column. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
def tiltedRow (x : AffineB.Fiber (target K dst₁)) (j : ℕ) : CubicRow K :=
  let q := actualRow x j
  {q with z:=q.z/(origInput x.val).t^2}

omit [Algebra PencilField K] [CharZero K] in
theorem tilt {q : CubicRow K} {x a b t : K} (e : q.equation x a b) (n : t≠0) :
    CubicRow.equation {q with z:=q.z/t^2} x a (b*t^2) := by
  have y : b*t^2*(q.z/t^2)=b*q.z := by
    rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ n)]
  dsimp only [CubicRow.equation,CubicRow.run] at e ⊢
  rw [y]
  exact e

theorem tilt_actual (x : AffineB.Fiber (target K dst₁))
    (sn : (origInput x.val).s≠0) (tn : (origInput x.val).t≠0)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let w := origInput x.val
    (tiltedRow x j).equation w.x (w.x*w.s) (w.u/w.s*w.t^2) :=
  tilt (q:=actualRow x j)
    (normalize_row (c:=(parameter K)^(j%2)) sn (cubic_raw x.val j hj)) tn

theorem tilt_integral (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (e : oddScale A.valuation x=A.valuation (parameter K))
    (j : ℕ)
    (z : A.valuation (tiltedRow x j).z ≤ 1) (d : A.valuation (actualRow x j).d ≤ 1) :
    (tiltedRow x j).Integral A := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let τ := parameter K
  let g := parityGrade A.valuation (A.valuation τ)
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have sc := scaled_divisions hc x ht
  rw [e] at sc
  obtain ⟨_,t0,v0,_,w0,_,_⟩ := sc
  have y0 : g.Good Y := target_grade A.valuation (A.valuation τ) hc x le_rfl
  obtain ⟨r0,r1,r2,r3,_⟩ := graded_four g hy ok.cent y0 t0 v0 w0
  exact ⟨rescale_le hn (r0 j),rescale_le hn (r1 j),rescale_le hn (r2 j),
    rescale_le hn (r3 j),z,d⟩

#print axioms tilt_actual
#print axioms tilt_integral
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
