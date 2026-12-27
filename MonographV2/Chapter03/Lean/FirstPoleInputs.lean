import FirstPoleLeading
import FirstPoleTransform

/-! Normalized rows of the cubic from the original fiber. All six
coordinates use the same parity convention in each row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

def actualRow (x : AffineB.Fiber (target K dst₁)) (j : ℕ) : CubicRow K :=
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  let c := τ^(j%2)
  ⟨(shiftR0 Q V).coeff j/c,(shiftR1 Q V U).coeff j/c,(shiftR2 Q V U).coeff j/c,
    (shiftR3 Q V U).coeff j/c,w.s*(L.coeff j-if j=3 then P.coeff 11 else 0)/c,
    shiftLin w.s w.r U j/c/w.s⟩

omit [CharZero K] [Algebra PencilField K] in
theorem normalize_row {q m n e f d x s b c : K} (hs : s≠0)
    (h : 0=q+x*m+x^2*n+x^3*e+f*b-x*d) :
    CubicRow.equation ⟨q/c,m/c,n/c,e/c,s*f/c,d/c/s⟩ x (x*s) (b/s) := by
  have h1 : b/s*(s*f/c)=f*b/c := by
    rw [←mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ hs]
    ring
  have h2 : x*s*(d/c/s)=x*d/c := by
    rw [mul_assoc,mul_div_cancel₀ _ hs,mul_div_assoc]
  dsimp only [CubicRow.equation,CubicRow.run]
  rw [h1,h2]
  linear_combination -c⁻¹*h

theorem original_cubic (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let w := origInput x.val
    (actualRow x j).equation w.x (w.x*w.s) (w.u/w.s) := by
  have hs := (displacements hc x ht h4 pole).1
  exact normalize_row (c:=(parameter K)^(j%2)) (A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hs)))
    (cubic_raw x.val j hj)

theorem lower_integral (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3)
    (e : A.valuation (actualRow x j).e≤1) (d : A.valuation (actualRow x j).d≤1) :
    (actualRow x j).Integral A := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let τ := parameter K
  let g := parityGrade A.valuation (A.valuation τ)
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have sc := scaled_divisions hc x ht
  rw [oddScale_eq hc x ht h4 pole] at sc
  obtain ⟨_,t0,v0,_,w0,_,_⟩ := sc
  have y0 : g.Good Y := target_grade A.valuation (A.valuation τ) hc x le_rfl
  obtain ⟨r0,r1,r2⟩ := SecondPole.pure_reciprocal_pair g hy ok.cent y0 t0 v0 w0
  refine ⟨rescale_le hn (r0 j),rescale_le hn (r1 j),rescale_le hn (r2 j),e,?_,d⟩
  obtain ⟨_,hf,hg,hj0,_,_⟩ := exact_odd_columns hc x ht h4 pole
  change A.valuation (w.s*(L.coeff j-if j=3 then P.coeff 11 else 0)/τ^(j%2))≤1
  rcases hj with rfl|rfl|rfl
  · rw [ite_eq_right (by decide),sub_zero,show L.coeff 6=w.f from ok.L6,
      show (6:ℕ)%2=0 from rfl,pow_zero,div_one]
    exact hf
  · rw [ite_eq_right (by decide),sub_zero,show L.coeff 5=w.g from ok.L5,
      show (5:ℕ)%2=1 from rfl,pow_one]
    exact hg
  rw [ite_eq_left rfl,show (3:ℕ)%2=1 from rfl,pow_one]
  exact hj0

#print axioms original_cubic
#print axioms lower_integral
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
