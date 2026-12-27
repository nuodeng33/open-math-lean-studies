import FirstPoleJetTrace
import FirstPoleRadical

/-! Exact first-order equations when the large odd direction precedes
the first variation of the target. No sign or uniformizer choice is made. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 25500

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ω : K}

theorem freeFactor_nonzero (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (large : A.valuation (parameter K)<A.valuation ω) :
    shadow A ω (freeFactor x.val d) 1 ≠ 0 := by
  intro hz
  have g := freeFactor_good hc x ht h4 hd
  rw [←he] at g
  obtain ⟨u,h,s,b⟩ := smaller_when_zero hn large g hz
  exact (not_le.mpr s) (he.le.trans (freeFactor_minimal hc x h b))

theorem freeFactor_grades (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) (he : A.valuation ω=freeScale A.valuation x) :
    let T := freeFactor x.val d
    let Y := AffineB.F x.val
    let g := parityGrade A.valuation (A.valuation ω)
    g.Good T ∧ g.Good Y ∧ g.Good (vOf Y T) ∧ g.Good (wOf Y T) ∧
      g.Good (lOf Y T) ∧ g.Good (pOf Y T) ∧ g.Good (Y%ₘT) := by
  let T := freeFactor x.val d
  let Y := AffineB.F x.val
  let g := parityGrade A.valuation (A.valuation ω)
  have hy : Centered Y 32 := AffineB.F_top _
  have t : Centered T 12 := freeFactor_center _ _
  have g0 : g.Good T := by
    unfold g
    rw [he]
    exact freeFactor_good hc x ht h4 hd
  have y : g.Good Y := target_grade _ _ hc x
    (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans he.ge))
  obtain ⟨v,p,w,l⟩ := finite_high_graded_div g hy t y g0
  exact ⟨g0,y,v,w,l,p,(g.good_div_mod _ _ y g0 t.monic (by rw [t.degree])).2⟩

omit [CharZero K] [Algebra PencilField K] in
theorem pair_relations (hn : ω≠0) (hs : A.valuation ω<1) {T Y V W L P R : K[X]}
    (tc : T=L+V*W) (yc : Y=R+T*P+T*T*V)
    (hg : let g := parityGrade A.valuation (A.valuation ω)
          g.Good T ∧ g.Good Y ∧ g.Good V ∧ g.Good W ∧ g.Good L ∧ g.Good P ∧ g.Good R) :
    let f := shadow A ω
    f T 0=f L 0+f V 0*f W 0 ∧
    f T 1=f L 1+f V 1*f W 0+f V 0*f W 1 ∧
    f Y 0=f R 0+f T 0*f P 0+f T 0*f T 0*f V 0 ∧
    f Y 1=f R 1+f T 1*f P 0+f T 0*f P 1+2*f T 0*f T 1*f V 0+f T 0*f T 0*f V 1 := by
  let g := parityGrade A.valuation (A.valuation ω)
  obtain ⟨t,_,v,w,l,p,r⟩ := hg
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [tc,shadow_add hn l (g.good_mul v w),shadow_even_mul hn hs v w]
  · rw [tc,shadow_add hn l (g.good_mul v w),shadow_odd_mul hn hs v w,add_assoc]
  · rw [yc,shadow_add hn (g.good_add r (g.good_mul t p)) (g.good_mul (g.good_mul t t) v),
      shadow_add hn r (g.good_mul t p),shadow_even_mul hn hs t p,
      shadow_even_mul hn hs (g.good_mul t t) v,shadow_even_mul hn hs t t]
  rw [yc,shadow_add hn (g.good_add r (g.good_mul t p)) (g.good_mul (g.good_mul t t) v),
    shadow_add hn r (g.good_mul t p),shadow_odd_mul hn hs t p,
    shadow_odd_mul hn hs (g.good_mul t t) v,shadow_odd_mul hn hs t t,
    shadow_even_mul hn hs t t]
  ring

theorem freeFactor_equations (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) :
    let T := freeFactor x.val d
    let Y := AffineB.F x.val
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let R := Y%ₘT
    let f := shadow A ω
    f T 0=f L 0+f V 0*f W 0 ∧
    f T 1=f L 1+f V 1*f W 0+f V 0*f W 1 ∧
    f Y 0=f R 0+f T 0*f P 0+f T 0*f T 0*f V 0 ∧
    f Y 1=f R 1+f T 1*f P 0+f T 0*f P 1+2*f T 0*f T 1*f V 0+f T 0*f T 0*f V 1 := by
  intro T Y V W L P R f
  have t0 : T=L+V*W := (modByMonic_add_div _ _).symm
  have y0 : Y=R+T*P+T*T*V := (v_decompose _ _).symm
  exact pair_relations hn hs t0 y0 (freeFactor_grades hc x ht h4 hd he)

theorem freeFactor_divides (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) :
    let T := freeFactor x.val d
    let Y := AffineB.F x.val
    let f := shadow A ω
    f T 0 ∣ f T 1 * f (pOf Y T) 0 + f (Y%ₘT) 1 := by
  intro T Y f
  obtain ⟨_,_,_,j⟩ := freeFactor_equations hc x ht h4 hd hn he hs
  have z : f Y 1=0 := shadow_zero_of_small hn
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  let P := pOf Y T
  let V := vOf Y T
  refine ⟨-(f P 1+2*f T 1*f V 0+f T 0*f V 1),?_⟩
  change f Y 1=f (Y%ₘT) 1+f T 1*f P 0+f T 0*f P 1+2*f T 0*f T 1*f V 0+
    f T 0*f T 0*f V 1 at j
  rw [z] at j
  change f T 1*f P 0 + f (Y%ₘT) 1 = _
  linear_combination -j

#print axioms freeFactor_nonzero
#print axioms freeFactor_grades
#print axioms freeFactor_equations
#print axioms freeFactor_divides
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
