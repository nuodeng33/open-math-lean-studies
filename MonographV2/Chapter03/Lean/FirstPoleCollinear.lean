import FirstPoleFinite

/-! Reduction at a pole of the octic coefficient. The low linear
displacements are absorbed into the coefficient of x only after
verifying the bound at the specified odd scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000


variable {K : Type} [Field K] {A : ValuationSubring K}

theorem CubicRow.pole_limits {r : CubicRow K} {x u : K} (h : r.equation x 0 u)
    (f : r.Integral A) (hx : 1 < A.valuation x) :
    (A.valuation (u/x^3)<1 → red A r.e=0) ∧
    (1≤A.valuation (u/x^3) → red A r.z= -red A ((u/x^3)⁻¹)*red A r.e) := by
  have hn := A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hx))
  have hi : A.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx
  have lim : reads A (r.reverse.run x⁻¹) (red A r.e) :=
    ⟨f.reverse.bound hi.le,f.reverse.limit hi⟩
  have eq := h.flip hn
  rw [zero_div,equation,zero_mul] at eq
  change r.reverse.run x⁻¹ + u/x^3*r.z=0 at eq
  constructor
  · intro hsmall
    have e : A.valuation (u/x^3*r.z)<1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le f.z).trans_lt hsmall
    have z := (lim.add (reads.of_lt e)).2
    rw [eq,red_zero,add_zero] at z
    exact z.symm
  intro hlarge
  have hb : u/x^3≠0 :=
    A.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hlarge))
  have he : A.valuation ((u/x^3)⁻¹)≤1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hlarge
  have prod := ((reads.of_le he).mul lim).add (reads.of_le f.z)
  have e : (u/x^3)⁻¹*r.reverse.run x⁻¹ + r.z=0 := by
    rw [show r.reverse.run x⁻¹ = -(u/x^3*r.z) from eq_neg_of_add_eq_zero_left eq,
      mul_neg,inv_mul_cancel_left₀ hb,neg_add_cancel]
  have z := prod.2
  rw [e,red_zero] at z
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right z.symm

variable [CharZero K] [Algebra PencilField K]

def absorbedRow (x : AffineB.Fiber (target K dst₁)) (ω : K) (j : ℕ) : CubicRow K :=
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let c := ω^(j%2)
  ⟨(shiftR0 Q V).coeff j/c,((shiftR1 Q V U).coeff j-shiftLin w.s w.r U j)/c,
    (shiftR2 Q V U).coeff j/c,(shiftR3 Q V U).coeff j/c,
    (L.coeff j-if j=3 then P.coeff 11 else 0)/c,0⟩

theorem absorbed_equation (x : AffineB.Fiber (target K dst₁)) (ω : K)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let w := origInput x.val
    (absorbedRow x ω j).equation w.x 0 w.u := by
  have lemma1 {q m n e f d x b c : K}
      (h : 0=q+x*m+x^2*n+x^3*e+f*b-x*d) :
      CubicRow.equation ⟨q/c,(m-d)/c,n/c,e/c,f/c,0⟩ x 0 b := by
    dsimp only [CubicRow.equation,CubicRow.run]
    linear_combination -c⁻¹*h
  exact lemma1 (c:=ω^(j%2)) (cubic_raw x.val j hj)

theorem absorbed_integral (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {ω : K} (hn : ω≠0) (hd : oddScale A.valuation x ≤ A.valuation ω)
    (hr : A.valuation (origInput x.val).r ≤ A.valuation ω)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    (absorbedRow x ω j).Integral A := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let P := pOf Y T
  let g := parityGrade A.valuation (A.valuation ω)
  have hy : Centered Y 32 := AffineB.F_top _
  have ht' : Centered T 12 := section_center _ _
  have sc := scaled_divisions hc x ht
  have y : g.Good Y := target_grade A.valuation (A.valuation ω) hc x
    (((le_max_left _ _).trans (le_max_left _ _)).trans hd)
  obtain ⟨_,t0,v0,p0,w0,l0,_⟩ := sc
  obtain ⟨r0,r1,r2,r3,u⟩ := graded_four g hy ht' y
    (stretch_grade hd t0) (stretch_grade hd v0) (stretch_grade hd w0)
  obtain ⟨s,r⟩ := low_displacement_integral hc x ht h4
  have d := graded_shift g (s:=w.s) (r:=w.r) ⟨s,fun z => False.elim (by omega)⟩
    ⟨r,fun _ => hr⟩ u j hj
  have m : g.pure j ((shiftR1 Q V U).coeff j-shiftLin w.s w.r U j) := by
    rw [sub_eq_add_neg]
    exact g.add (r1 j) (g.neg d)
  have l : g.pure j (L.coeff j-if j=3 then P.coeff 11 else 0) := by
    by_cases he : j=3
    · rw [ite_eq_left he,sub_eq_add_neg]
      exact g.add (stretch_grade hd l0 j) (g.neg (g.period (by omega) (stretch_grade hd p0 11)))
    rw [ite_eq_right he,sub_zero]
    exact stretch_grade hd l0 j
  exact ⟨rescale_le hn (r0 j),rescale_le hn m,rescale_le hn (r2 j),
    rescale_le hn (r3 j),rescale_le hn l,by change A.valuation 0 ≤ 1; simp⟩

#print axioms CubicRow.pole_limits
#print axioms absorbed_equation
#print axioms absorbed_integral
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
