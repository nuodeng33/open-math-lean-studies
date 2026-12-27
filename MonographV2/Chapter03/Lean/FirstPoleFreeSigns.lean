import FirstPeakPlace
import FirstPoleChart
import OrderedB.OddDegree
import Mathlib.Tactic.Linarith

/-! Real embeddings of the actual odd residue field. A sum of squares
excludes both polynomials in the ratio of the linear and constant scales.
The ambient residue field need not have an ordering. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
open Tail MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

theorem real_odd_place (q : FirstPlaces) (hf : Odd (firstInertia q)) :
    Nonempty (peakK q →+* ℝ) := by
  obtain ⟨hy,odd⟩ := odd_labels q hf
  obtain ⟨w,hw⟩ := (OrderedB.independent_dense (n:=31)).nonempty
  change AlgebraicIndependent ℚ w at hw
  let D := IntermediateField.adjoin ℚ (Set.range (peakY q))
  let φ : D →ₐ[ℚ] ℝ := (IntermediateField.adjoin ℚ (Set.range w)).val.comp
    (hy.aevalEquivField.symm.trans hw.aevalEquivField).toAlgHom
  let _ : FiniteDimensional D (peakK q) := .of_finrank_pos odd.pos
  obtain ⟨f,_⟩ := OrderedB.odd_extension (L:=peakK q) odd φ.toRingHom
  exact ⟨f⟩

theorem real_pair (x : ℝ) :
    3*x^2+x+5≠0 ∧ 9*x^4-3*x^3+22*x^2-2*x+10≠0 := by
  constructor
  · intro e
    nlinarith only [e,sq_nonneg (6*x+1)]
  intro e
  nlinarith only [e,sq_nonneg (3*x^2-x/2),sq_nonneg (x-1),sq_nonneg x]

theorem ratio_odd_place (q : FirstPlaces) (hf : Odd (firstInertia q)) (x : peakK q) :
    3*x^2+x+5≠0 ∧ 9*x^4-3*x^3+22*x^2-2*x+10≠0 := by
  obtain ⟨f⟩ := real_odd_place q hf
  obtain ⟨a,b⟩ := real_pair (f x)
  constructor
  · intro e
    apply a
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg f e
  intro e
  apply b
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg f e

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}

theorem original_ratio (hs : supports A.valuation q σ) (hf : Odd (firstInertia q)) :
    let a := origInput (original K σ).val
    let z := a.t⁻¹
    let r := (z*a.r/a.g)/(z^2*a.c)
    let x := red A r
    a.t≠0 → A.valuation r≤1 →
      3*x^2+x+5≠0 ∧ 9*x^4-3*x^3+22*x^2-2*x+10≠0 := by
  intro a z r x ht hr
  have row : sendRaw (firstMap σ) sourceRows=originalRows (original K σ).val :=
    (rows_image σ).trans (actual_extract _).symm
  have t : σ sourceRows.t=a.t := congrArg Raw.t row
  have c : σ sourceRows.c=a.c := congrArg Raw.c row
  have g : σ sourceRows.G=a.g := congrArg Raw.G row
  have u : σ sourceRows.r=a.r := congrArg Raw.r row
  let a₀ := sourceRows.t*sourceRows.r/(sourceRows.G*sourceRows.c)
  have e : σ a₀=r := by
    unfold a₀ r z
    rw [map_div₀,map_mul,map_mul,t,c,g,u]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
    linear_combination -a.t*a.r*a.g⁻¹*a.c⁻¹*(inv_mul_cancel₀ ht)
  obtain ⟨y,hy⟩ := captures hs a₀ (e.symm ▸ hr)
  rw [e] at hy
  change restrictResidue hs y=x at hy
  obtain ⟨m,n⟩ := ratio_odd_place q hf y
  constructor
  · intro a
    apply m
    apply (restrictResidue hs).injective
    rw [map_add,map_add,map_mul,map_pow,map_ofNat,map_ofNat,map_zero,hy]
    exact a
  intro a
  apply n
  apply (restrictResidue hs).injective
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,hy]
  exact a

#print axioms real_odd_place
#print axioms real_pair
#print axioms ratio_odd_place
#print axioms original_ratio
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
