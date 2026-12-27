import FirstPolePDef

/-! The first pencil has no escaping linear or quadratic displacement
above an integral fourth and higher part. No assumption is made on
the constant displacement, the order of x, or the residue degree. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem low_excluded (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r) : False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  have h := two_high_cases hc x ht h4 pole
  obtain ⟨m,r,v,w⟩ := original_matches hc x ht h4 pole
  have tri := fiber_triangle hc x ht h4 pole
  have hs := (displacements hc x ht h4 pole).1
  have nz := odd_nonzero hc x ht h4 pole
  have src := original_cubic hc x ht h4 pole
  apply fiber_contradiction hc x ht h4 pole
  exact (fromFiber A x).cubic_cases tri (src 6 (by decide)) (src 5 (by decide))
    (src 3 (by decide)) r v w m hs h.1 (fun hx => ⟨nz,h.2 hx⟩)

theorem low_displacement_integral (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1) :
    A.valuation (origInput x.val).s≤1 ∧ A.valuation (origInput x.val).r≤1 :=
  max_le_iff.mp (le_of_not_gt (low_excluded hc x ht h4))

theorem positive_coefficients (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1) :
    ∀ i : ℕ, 0 < i → A.valuation ((AffineB.twelfth x.val).coeff i)≤1 := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let W := wOf Y T
  obtain ⟨hs,hr⟩ := low_displacement_integral hc x ht h4
  obtain ⟨t0,_,w0,_,_,_⟩ := Cubic.integral_divisions (Cubic.integral_model hc x ht)
  intro i hi
  rw [←(original_factors x.val).2]
  change A.valuation ((T+C w.t*W+C w.s*X^2+C w.r*X+C w.c).coeff i)≤1
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,
    ite_eq_right (by omega : i≠0),add_zero]
  refine A.valuation.map_add_le (A.valuation.map_add_le (A.valuation.map_add_le (t0 _)
    (Six.times_bounded A.valuation h4 (w0 _))) (Six.times_bounded A.valuation hs ?_))
    (Six.times_bounded A.valuation hr ?_)
  all_goals split <;> simp

#print axioms low_excluded
#print axioms low_displacement_integral
#print axioms positive_coefficients
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
