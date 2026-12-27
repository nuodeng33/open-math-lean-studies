import FirstPoleInputs
import FirstPoleLowResult

/-! A pole in u with x bounded reduces three columns to zero at
the chosen odd scale. The scale need not be the target parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K]

theorem graded_four (g : Grade K) {Y T : K[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hY : g.Good Y) (hT : g.Good T) (hV : g.Good (vOf Y T)) (hW : g.Good (wOf Y T)) :
    let Q := Y/ₘT
    let V := vOf Y T
    let U := wbar V (wOf Y T)
    g.Good (shiftR0 Q V) ∧ g.Good (shiftR1 Q V U) ∧ g.Good (shiftR2 Q V U) ∧
    g.Good (shiftR3 Q V U) ∧ g.Good U := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  have hU : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have hQ : g.Good Q := (g.good_div_mod Y T hY hT ht.monic (by rw [ht.degree])).1
  have hv : Centered V 8 := v_top hy ht
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have h0 := g.good_div_mod Q V hQ hV hv.monic h8
  have h1 := g.good_div_mod (U*shiftH0 Q V) V (g.good_mul hU h0.1) hV hv.monic h8
  have h2 := g.good_div_mod (U*shiftH1 Q V U) V (g.good_mul hU h1.1) hV hv.monic h8
  have h3 := g.good_div_mod (U*shiftH2 Q V U) V (g.good_mul hU h2.1) hV hv.monic h8
  exact ⟨h0.2,h1.2,h2.2,h3.2,hU⟩

theorem graded_shift (g : Grade K) {s r : K} {U : K[X]}
    (hs : g.pure 2 s) (hr : g.pure 1 r) (hu : g.Good U)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    g.pure j (shiftLin s r U j) := by
  rcases hj with rfl|rfl|rfl
  · rw [shiftLin,ite_eq_left rfl]
    exact g.period (by decide) hs
  · rw [shiftLin,ite_eq_right (by decide),ite_eq_left rfl]
    exact g.period (by decide) hr
  rw [shiftLin,ite_eq_right (by decide),ite_eq_right (by decide)]
  exact g.add (g.mul hs (hu 1)) (g.mul hr (hu 2))

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

omit [CharZero K] [Algebra PencilField K] in
theorem stretch_grade {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ} {a b : Γ} (h : a ≤ b) {F : K[X]}
    (f : (parityGrade ν a).Good F) :
    (parityGrade ν b).Good F := fun i =>
  ⟨(f i).1,fun u => ((f i).2 u).trans h⟩

theorem vertical_cut (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : A.valuation (origInput x.val).x≤1) (hu : 1 < A.valuation (origInput x.val).u)
    {ω : K} (hn : ω ≠ 0) (hd : oddScale A.valuation x ≤ A.valuation ω)
    (hr : A.valuation (origInput x.val).r ≤ A.valuation ω)
    (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let L := lOf Y T
    let P := pOf Y T
    A.valuation ((L.coeff j-if j=3 then P.coeff 11 else 0)/ω^(j%2))<1 := by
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
  obtain ⟨_,t0,v0,_,w0,_,_⟩ := sc
  obtain ⟨r0,r1,r2,r3,u⟩ := graded_four g hy ht' y
    (stretch_grade hd t0) (stretch_grade hd v0) (stretch_grade hd w0)
  obtain ⟨s,r⟩ := low_displacement_integral hc x ht h4
  have p : g.pure 0 w.x := ⟨hx,fun z => False.elim (by omega)⟩
  have l := graded_shift g (s:=w.s) (r:=w.r) ⟨s,fun z => False.elim (by omega)⟩
    ⟨r,fun _ => hr⟩ u j hj
  have times {z : K} (h : g.pure j z) : g.pure j (w.x*z) := by
    simpa only [zero_add] using g.mul p h
  have q : g.pure j (w.u*(L.coeff j-if j=3 then P.coeff 11 else 0)) := by
    have e := cubic_raw x.val j hj
    dsimp only at e
    rw [show w.u*(L.coeff j-if j=3 then P.coeff 11 else 0)=
      w.x*shiftLin w.s w.r U j-
        ((shiftR0 Q V).coeff j+w.x*((shiftR1 Q V U).coeff j+
          w.x*((shiftR2 Q V U).coeff j+w.x*(shiftR3 Q V U).coeff j))) by
        unfold L P U V W Q T Y w
        linear_combination -e]
    rw [sub_eq_add_neg]
    exact g.add (times l) (g.neg (g.add (r0 j)
      (times (g.add (r1 j) (times (g.add (r2 j) (times (r3 j))))))))
  have a := rescale_le hn q
  rw [mul_div_assoc] at a
  exact tiny_factor zero_lt_one hu a

#print axioms graded_four
#print axioms graded_shift
#print axioms vertical_cut
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
