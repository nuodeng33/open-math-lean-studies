import FirstPoleFamily
import FirstPoleRelation
import FirstPolePSlope
import FirstPoleInputs

/-! The normalized quotient and lower equations refer to the same
original fiber and to the same coefficient on each of its three rows. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2450000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem original_matches (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) :
    let p := fromFiber A x
    let r := actualRow x 6
    let v := actualRow x 5
    let w := actualRow x 3
    p.Matches r v w ∧ r.Integral A ∧ v.Integral A ∧ w.Integral A := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let τ := parameter K
  let R := shiftR3 Q V U
  let p := fromFiber A x
  have hn : τ≠0 := parameter_ne K
  have hs : 1 < A.valuation w.s := (displacements hc x ht h4 pole).1
  have hsn : w.s≠0 := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hs))
  obtain ⟨u2,u1,e6,e5,e3,_⟩ := actual_directions hc x ht h4 pole
  have d6 : (actualRow x 6).d=1 := by
    change shiftLin w.s w.r U 6/τ^(6%2)/w.s=1
    rw [shiftLin,ite_eq_left rfl,show (6:ℕ)%2=0 from rfl,pow_zero,div_one,div_self hsn]
  have rt : A.valuation (w.r/τ)≤1 := (exact_odd_columns hc x ht h4 pole).2.2.2.2.1
  have r5 : reads A (w.r/τ/w.s) 0 := by
    apply reads.of_lt
    apply tiny_factor zero_lt_one hs
    rw [mul_div_cancel₀ _ hsn]
    exact rt
  have d5 : reads A (actualRow x 5).d 0 := by
    change reads A (shiftLin w.s w.r U 5/τ^(5%2)/w.s) 0
    rw [shiftLin,ite_eq_right (by decide),ite_eq_left rfl,show (5:ℕ)%2=1 from rfl,pow_one]
    exact r5
  have d3 : reads A (actualRow x 3).d (p.core 4) := by
    change reads A (shiftLin w.s w.r U 3/τ^(3%2)/w.s) (view A τ V 5)
    rw [shiftLin,ite_eq_right (by decide),ite_eq_right (by decide),
      show (3:ℕ)%2=1 from rfl,pow_one,
      show (w.s*U.coeff 1+w.r*U.coeff 2)/τ/w.s =
        U.coeff 1/τ+w.r/τ/w.s*U.coeff 2 by field_simp]
    have p0 := u1.add (r5.mul u2)
    rw [zero_mul,add_zero] at p0
    exact p0
  have top6 : reads A (actualRow x 6).e (p.core 5-2*p.core 7) := by
    change reads A (R.coeff 6/τ^(6%2)) _
    rw [show (6:ℕ)%2=0 from rfl,pow_zero,div_one]
    exact e6
  have top5 : reads A (actualRow x 5).e (p.core 4) := by
    change reads A (R.coeff 5/τ^(5%2)) _
    rw [show (5:ℕ)%2=1 from rfl,pow_one]
    exact e5
  have top3 : reads A (actualRow x 3).e (2*(p.core 5-p.core 7)*p.core 4-p.chi) := by
    change reads A (R.coeff 3/τ^(3%2)) _
    rw [show (3:ℕ)%2=1 from rfl,pow_one]
    exact e3
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,d6,d5.2,d3.2,top6.2,top5.2,top3.2⟩,
    lower_integral hc x ht h4 pole 6 (by decide) top6.1 (by rw [d6,map_one]),
    lower_integral hc x ht h4 pole 5 (by decide) top5.1 d5.1,
    lower_integral hc x ht h4 pole 3 (by decide) top3.1 d3.1⟩

#print axioms original_matches
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
