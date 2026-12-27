import FirstPoleAxisRowFormula
import FirstPoleLowFactor

/-! Reduction commutes with the bounded slope subtraction in
both layers. Only the product of the two polynomial factors has
a nontrivial mixed term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000


variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}
namespace Tangent


theorem shadow_scalar (hn : ω≠0) {x : K} (hx : A.valuation x≤1)
    {P : K[X]} (p : (parityGrade A.valuation (A.valuation ω)).Good P)
    (i : ℕ) :
    shadow A ω (C x*P) i=C (red A x)*shadow A ω P i := by
  ext j
  rw [shadow_coeff,coeff_C_mul,shadow_coeff]
  simp only [view,layer,coeff_C_mul,mul_div_assoc]
  exact red_mul hx (rescale_le hn (p _))

theorem shifted_rows (hn : ω≠0) (hs : A.valuation ω<1)
    {x b : K} (hx : A.valuation x≤1) (hb : A.valuation b≤1)
    {V W L B : K[X]}
    (v : (parityGrade A.valuation (A.valuation ω)).Good V)
    (w : (parityGrade A.valuation (A.valuation ω)).Good W)
    (l : (parityGrade A.valuation (A.valuation ω)).Good L)
    (u : (parityGrade A.valuation (A.valuation ω)).Good (wbar V W))
    (e : V-B=C x*shiftPair V W b) :
    let g := parityGrade A.valuation (A.valuation ω)
    let G := shiftPair V W b
    let Q := adjustL W L B G x
    let f := shadow A ω
    g.Good G ∧ g.Good B ∧ g.Good Q ∧
      (f G 0).coeff 1=(f V 0).coeff 3-(f W 0).coeff 1 ∧
      (f G 1).coeff 0=(f V 1).coeff 2-(f W 1).coeff 0 ∧
      f B 0=f V 0-C (red A x)*f G 0 ∧
      f B 1=f V 1-C (red A x)*f G 1 ∧
      f Q 0=f L 0-C (red A x)*(f B 0-f W 0*f G 0) ∧
      f Q 1=f L 1-C (red A x)*(f B 1-(f W 1*f G 0+f W 0*f G 1)) := by
  intro g G Q f
  have x0 : g.pure 0 x := ⟨hx,fun i => False.elim (by omega)⟩
  have b0 : g.pure 0 b := ⟨hb,fun i => False.elim (by omega)⟩
  have gg : g.Good G := g.good_add u (g.constant b0)
  have eq : B=V-C x*G := by unfold G;rw [←e,sub_sub_cancel]
  have gb : g.Good B := by rw [eq];exact g.good_sub v (g.good_mul (g.constant x0) gg)
  have d : g.Good (B-W*G) := g.good_sub gb (g.good_mul w gg)
  have gq : g.Good Q := g.good_sub l (g.good_mul (g.constant x0) d)
  have h : ∀ i, f B i=f V i-C (red A x)*f G i := by
    intro i
    unfold f
    rw [eq,shadow_sub hn v (g.good_mul (g.constant x0) gg),shadow_scalar hn hx gg]
  have h' : ∀ i, f Q i=f L i-C (red A x)*(f B i-f (W*G) i) := by
    intro i
    unfold Q adjustL f
    rw [shadow_sub hn l (g.good_mul (g.constant x0) d),shadow_scalar hn hx d,
      shadow_sub hn gb (g.good_mul w gg)]
  have fix := shift_data (p:=b) (a:=1) hn v w (by rw [map_one])
  simp only [map_one,one_mul,red_one] at fix
  refine ⟨gg,gb,gq,?_,?_,h 0,h 1,?_,?_⟩
  · unfold f
    rw [shadow_coeff V,shadow_coeff W]
    exact fix.2.2.1
  · unfold f
    rw [shadow_coeff V,shadow_coeff W]
    unfold G shiftPair
    rw [fix.2.2.2,coeff_C_zero]
  · rw [h' 0]
    unfold f
    rw [shadow_even_mul hn hs w gg]
  rw [h' 1]
  unfold f
  rw [shadow_odd_mul hn hs w gg]

#print axioms shadow_scalar
#print axioms shifted_rows
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
