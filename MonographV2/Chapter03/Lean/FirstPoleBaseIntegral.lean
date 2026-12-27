import FirstPoleThird

/-! The high section is integral at every actual point with bounded upper
coefficients. All quotient data used for the low rows are integral in the
same valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Cubic
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem integral_model (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) :
    ∃ P S : v.integer[X], Centered P 32 ∧ Centered S 12 ∧
      P.map v.integer.subtype = AffineB.F x.val ∧
      S.map v.integer.subtype = sectionT (AffineB.F x.val) (origInput x.val) := by
  obtain ⟨a,b,d,f,g⟩ := source_integral hc x ht
  let w := origInput x.val
  let u := (baseMap K).comp (C.comp (algebraMap ℚ (L 31)))
  have hu (r : ℚ) : u r ∈ v.integer := hc.bound _
  let := (u.codRestrict v.integer hu).toAlgebra
  let φ : v.integer →ₐ[ℚ] K := rat v.integer.subtype
  let label : Fin 31 → v.integer := fun j =>
    ⟨target K dst₁ j,by rw [target_eq]; exact hc.bound _⟩
  let P := NormalB.target label
  let Y := AffineB.F x.val
  have hp : Centered P 32 := NormalB.target_top label
  have hpY : P.map φ.toRingHom=Y := by
    unfold P
    rw [NormalB.target_map]
    exact x.property.symm
  let input : RowInput v.integer := ⟨⟨w.a,a⟩,⟨w.b,b⟩,⟨w.d,d⟩,⟨w.f,f⟩,⟨w.g,g⟩,0,0,0,0,0,0⟩
  let S := sectionT P input
  let Z := sectionT Y {w with x:=0}
  have hs : Centered S 12 := section_center P input
  have hZ : S.map φ.toRingHom=Z := by
    unfold S
    rw [sectionT_map φ hp,hpY]
    have hi : mapInput φ input = (⟨w.a,w.b,w.d,w.f,w.g,0,0,0,0,0,0⟩:RowInput K) := by
      unfold mapInput input
      simp only [map_zero]
      rfl
    rw [hi]
    rfl
  let b := half (changeTerm Y w)
  have hb : v b ≤ 1 := by
    have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
    have h : v (changeTerm Y w) ≤ 1 := (third_integral hc x ht).2
    rw [←two_half (changeTerm Y w),map_mul,two,one_mul] at h
    exact h
  let low : v.integer := ⟨b,hb⟩
  refine ⟨P,S-C low*X^3,hp,?_,hpY,?_⟩
  · rw [sub_eq_add_neg]
    apply hs.add
    rw [natDegree_neg]
    have hm := monomial_bound low 3
    omega
  · change (S-C low*X^3).map φ.toRingHom = sectionT Y w
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,hZ,actual_original_x_section (AffineB.F_top x.val) w]
    rfl

omit [CharZero K] [Algebra PencilField K] in
theorem integral_divisions {Y T : K[X]}
    (model : ∃ P S : v.integer[X], Centered P 32 ∧ Centered S 12 ∧
      P.map v.integer.subtype=Y ∧ S.map v.integer.subtype=T) :
    (∀ j, v (T.coeff j)≤1) ∧
    (∀ j, v ((vOf Y T).coeff j)≤1) ∧ (∀ j, v ((wOf Y T).coeff j)≤1) ∧
    (∀ j, v ((lOf Y T).coeff j)≤1) ∧ (∀ j, v ((pOf Y T).coeff j)≤1) ∧
    (∀ j, v ((Y%ₘT).coeff j)≤1) := by
  obtain ⟨P,S,hp,hs,rfl,rfl⟩ := model
  let i := v.integer.subtype
  have step (B : v.integer[X]) (j : ℕ) : v ((B.map i).coeff j)≤1 := by
    rw [coeff_map]
    exact (B.coeff j).property
  have hV : (vOf P S).map i = vOf (P.map i) (S.map i) := by
    unfold vOf
    rw [map_divByMonic _ hs.monic,map_divByMonic _ hs.monic]
  have hv := v_top hp hs
  refine ⟨step S,?_,?_,?_,?_,?_⟩
  · rw [←hV]
    exact step _
  · unfold wOf
    rw [←hV,←map_divByMonic _ hv.monic]
    exact step _
  · unfold lOf
    rw [←hV,←map_modByMonic _ hv.monic]
    exact step _
  · unfold pOf
    rw [←map_divByMonic _ hs.monic,←map_modByMonic _ hs.monic]
    exact step _
  · rw [←map_modByMonic _ hs.monic]
    exact step _

#print axioms integral_model
#print axioms integral_divisions
end
end MultiplicationBudget.BReflection.GeometricMass.Cubic
