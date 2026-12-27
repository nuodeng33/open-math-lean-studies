import SecondActualPrimeLocal
import ActualUnscaledFiniteShared
import SecondPoleLinkCoordinates
import SecondOriginalTerminalLabels
import LocalOddRamification
import SecondPoleLinkBase
import SecondOriginalTerminalValuation

/-! The actual second pencil's unscaled, normal and extracted coordinates. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


section
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

abbrev secondInertia (q : SecondActualPrime) : ℕ :=
  Ideal.inertiaDeg (S:=C₂) q.val PencilBase

abbrev secondRamification (q : SecondActualPrime) : ℕ :=
  Ideal.ramificationIdx (S:=C₂) q.val PencilBase

#print axioms secondInertia
#print axioms secondRamification

abbrev secondV (q : SecondActualPrime) :=
  (actualSecondHeightOne q).valuation PencilSource

theorem second_target_integral (q : SecondActualPrime) (j : Fin 31) :
    secondV q (secondOriginalTargetLabels j) ≤ 1 := by
  rw [secondV,secondAdic_target_exact]
  exact pow_le_one₀ zero_le (secondAdic_trueParam_small q).le

theorem second_scalar_local_iff (q : SecondActualPrime) (x : PencilSource) :
    letI := q.property.1
    (∃ a : Localization.AtPrime q.val, primeToField q.val a=x) ↔ secondV q x ≤ 1 := by
  let _ : q.val.IsPrime := q.property.1
  exact SecondPole.local_image_iff (actualSecondHeightOne q) (primeToField q.val)
    (fun a => primeToField_map q.val a) x

theorem second_unscaled_iff (q : SecondActualPrime) :
    actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔
    ∀ j : Fin 31, secondV q (secondOriginalRawLabels j) ≤ 1 := by
  let _ : q.val.IsPrime := q.property.1
  change (∀ j : Fin 31, ∃ a : Localization.AtPrime q.val, primeToField q.val a=secondOriginalRawLabels j) ↔ _
  exact forall_congr' fun _ => second_scalar_local_iff q _

/-- No good-prime hypothesis. Every source coordinate, including each first-order
component of the first reflection, is recovered over the same localization. -/
theorem second_unscaled_iff_rows (q : SecondActualPrime) :
    actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔
      SecondPole.allBounds (secondV q) secondOriginalDualRow := by
  let _ : q.val.IsPrime := q.property.1
  let T := Localization.AtPrime q.val
  let _ : CommRing T := OreLocalization.instCommRing (R:=integralClosure PencilBase PencilSource)
    (S:=q.val.primeCompl)
  let _ : Algebra ℚ T := ((algebraMap PencilBase T).comp (algebraMap ℚ PencilBase)).toAlgebra
  exact second_raw_eleven (secondV q) (primeToField q.val)
    (second_scalar_local_iff q) (second_target_integral q)

#print axioms second_target_integral
#print axioms second_scalar_local_iff
#print axioms second_unscaled_iff
#print axioms second_unscaled_iff_rows
end
/-! The columns entering the second intermediate chart come from three
explicit unscaled label combinations in the original field. -/
section

open MultiplicationBudget.PencilTwist.Terminal

abbrev secondTrueY : Fin 31 → PencilSource := trueLabels familyTwo familyTwo_injective

def secondN := secondTrueY 27 - 7*secondTrueY 30*secondTrueY 29/8

theorem second_three_labels (q : SecondActualPrime) (j k l : Fin 31) :
    secondV q (secondTrueY j - 7*secondTrueY k*secondTrueY l/8) = 1 := by
  let y : Fin 31 → L 31 := fun i => algebraMap P31 (L 31) (MvPolynomial.X i)
  have hy : AlgebraicIndependent ℚ y := labels_independent (MvPolynomial.X : Fin 31 → P 31)
    (MvPolynomial.algebraicIndependent_X _ ℚ)
  let p : MvPolynomial (Fin 31) ℚ := MvPolynomial.X j -
    MvPolynomial.C (7/8)*MvPolynomial.X k*MvPolynomial.X l
  have hn : y j-7*y k*y l/8 ≠ 0 := by
    intro hz
    have h : MvPolynomial.aeval y p=0 := by
      simp only [p,map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
      norm_num
      linear_combination hz
    have he : p=0 := algebraicIndependent_iff.mp hy p h
    have h1 := congrArg (MvPolynomial.aeval (fun _ : Fin 31 => (1:ℚ))) he
    norm_num [p] at h1
  let φ : L 31 →+* PencilSource := (baseEmbedding familyTwo familyTwo_injective).comp C
  have hu : secondV q (φ (y j-7*y k*y l/8))=1 := secondAdic_constant_unit q hn
  rw [map_sub,map_div₀,map_mul,map_mul,map_ofNat,map_ofNat] at hu
  exact hu

theorem second_intermediate_units (q : SecondActualPrime) :
    secondV q secondN=1 ∧ secondV q (Q secondTrueY false)=1 ∧ secondV q (Q secondTrueY true)=1 :=
  ⟨second_three_labels q 27 30 29, second_three_labels q 26 30 28,
    second_three_labels q 25 29 28⟩

theorem second_exchanged_unit (q : SecondActualPrime) :
    secondV q (-secondTrueY 29/8)=1 := by
  let v := secondV q
  change v (-trueLabels familyTwo familyTwo_injective 29/8)=1
  have h29 : v (trueLabels familyTwo familyTwo_injective 29)=1 :=
    secondAdic_trueLabels_unit q 29
  rw [map_div₀,v.map_neg,h29]
  have h8 : v 8=1 := by
    simpa only [Nat.cast_ofNat] using secondAdic_nat_unit q 8 (by decide)
  rw [h8,div_one]

#print axioms secondTrueY
#print axioms secondN
#print axioms second_three_labels
#print axioms second_intermediate_units
#print axioms second_exchanged_unit
end
section

abbrev secondGood (q : SecondActualPrime) :=
  actualGood familyTwo familyTwo_special (family₂_sign_fixed _) q

private theorem second_quotient_neg :
    (-1 : PencilBase ⧸ zeroPrime (L 31)) ≠ 1 := by
  let π : PencilBase ⧸ zeroPrime (L 31) →+* L 31 :=
    Ideal.Quotient.lift (zeroPrime (L 31)) constantCoeff (by
      intro p hp
      rw [zeroPrime,←Polynomial.ker_constantCoeff] at hp
      exact RingHom.mem_ker.mp hp)
  intro h
  have he := congrArg π h
  rw [map_neg,map_one] at he
  norm_num at he

/-- The actual ramification factor is odd on every fixed residue-trivial
prime, including all such primes whose original source is unbounded. -/
theorem second_good_ramification_odd (q : SecondActualPrime) (hq : secondGood q) :
    Odd (secondRamification q) := by
  have hi : Function.Injective (algebraMap PencilBase C₂) := by
    intro a b h
    exact baseEmbedding_injective familyTwo familyTwo_injective (congrArg Subtype.val h)
  let _ : FaithfulSMul PencilBase C₂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let α := polynomialSign (L 31)
  let σ := fractionSign P31
  let hc : CommutesBase α σ :=
    actual_base_commutes familyTwo familyTwo_injective (family₂_sign_fixed _)
  let g := restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg := restrict_commutes α σ hc (fractionSign_involutive P31)
  let p := zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  change ∃ hfix : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q hfix = 1 at hq
  obtain ⟨hfix,hres⟩ := hq
  exact fixed_ramification_odd α g hg (restrict_involutive α σ hc (fractionSign_involutive P31))
    p hp X X_ne_zero rfl (polynomialSign_X _) second_quotient_neg q hfix hres

#print axioms secondGood
#print axioms second_good_ramification_odd
end
/-! The order and the residue are both taken at the physical prime of
familyTwo. No extension of the original pencil field is used here. -/
section
open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal

abbrev secondIdeal (q : SecondActualPrime) := (actualSecondHeightOne q).asIdeal
scoped instance (q : SecondActualPrime) : (secondIdeal q).IsMaximal :=
  q.property.1.isMaximal (actualSecond_ne_bot q)
scoped instance (q : SecondActualPrime) : (secondIdeal q).LiesOver (origin (L 31)) := by
  rw [origin_span]
  exact q.property.2

abbrev secondDVR (q : SecondActualPrime) := Localization.AtPrime (secondIdeal q)
scoped instance secondDVRRing (q : SecondActualPrime) : CommRing (secondDVR q) :=
  OreLocalization.instCommRing (R:=C₂) (S:=(secondIdeal q).primeCompl)
scoped instance secondDVRLocal (q : SecondActualPrime) : IsLocalRing (secondDVR q) :=
  Localization.AtPrime.isLocalRing (R:=C₂) (P:=secondIdeal q)
abbrev secondK (q : SecondActualPrime) := IsLocalRing.ResidueField (secondDVR q)

scoped instance (q : SecondActualPrime) : CharZero (secondK q) := by
  let i := (IsLocalRing.residue (secondDVR q)).comp (ground (F := L 31) (secondIdeal q))
  let _ := i.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap (L 31) (secondK q)).injective

abbrev secondY (q : SecondActualPrime) : Fin 31 → secondK q :=
  physicalLabels (A:=C₂) (secondIdeal q)

/-- No element of the original field, in particular no c/t², can
supply a square valuation for the base parameter at a good prime. -/
theorem second_no_square_order (q : SecondActualPrime) (hq : secondGood q)
    (c t : PencilSource) :
    let V := (actualSecondHeightOne q).valuation PencilSource
    V trueParam ≠ V (c/t^2)^2 := by
  let _ : (actualSecondHeightOne q).asIdeal.LiesOver (origin (L 31)) :=
    inferInstanceAs ((secondIdeal q).LiesOver (origin (L 31)))
  have hi : Function.Injective (algebraMap PencilBase C₂) := by
    intro a b h
    exact baseEmbedding_injective familyTwo familyTwo_injective (congrArg Subtype.val h)
  let _ : FaithfulSMul PencilBase C₂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  dsimp only
  intro he
  have hx : algebraMap C₂ PencilSource (algebraMap PencilBase C₂ X) = trueParam :=
    baseEmbedding_X familyTwo familyTwo_injective
  obtain ⟨r,hr⟩ := ratio_square_order (actualSecondHeightOne q) c t (by rw [hx];exact he)
  change (secondRamification q:ℤ)=2*r at hr
  obtain ⟨k,hk⟩ := second_good_ramification_odd q hq
  omega

/-- Both choices of the active label give a quadratic with nonzero
leading term over the original residue field. The conclusion singles out
the inertia factor of the actual prime. -/
theorem second_terminal_root_even (q : SecondActualPrime) (swap : Bool) (d : secondK q)
    (hr : 2*W (secondY q) swap d ^ 2 +
      3*Q (secondY q) swap*V (secondY q) swap d = 0) :
    Even (secondInertia q) := by
  obtain ⟨hy,hdeg⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ (secondY q) at hy
  change secondInertia q = Module.finrank ↥(generated (secondY q)) (secondK q) at hdeg
  rw [hdeg]
  obtain ⟨A,B,C₀,_D₀,hA,hq,hw,hv,_⟩ := coefficients_over_labels hy swap
  refine terminal_quadratic_even hy (lowSlot swap) (A^2) (-2*A*B)
    (-(2*B^2+3*A*C₀)) (3*A) (pow_ne_zero _ hA) (mul_ne_zero (by norm_num) hA) d ?_
  let φ := (generated (away (secondY q) (lowSlot swap))).val
  change secondY q (lowSlot swap) * φ (3*A) =
    φ (A^2)*d^2 + φ (-2*A*B)*d + φ (-(2*B^2+3*A*C₀))
  simp only [map_mul,map_ofNat,map_neg,map_pow,map_add]
  change secondY q (lowSlot swap) * (3*(A:secondK q)) =
    (A:secondK q)^2*d^2 + -2*(A:secondK q)*(B:secondK q)*d +
    -(2*(B:secondK q)^2+3*(A:secondK q)*(C₀:secondK q))
  rw [hq,hw,hv]
  unfold Terminal.W Terminal.V at hr
  linear_combination hr

/-- The terminal alternative refers to the retained d of the actual
twelfth-degree factor and to the actual c, t in the original fraction field. -/
def secondTerminalAlternative (q : SecondActualPrime) : Prop :=
  let v := (actualSecondHeightOne q).valuation PencilSource
  let z := secondOriginalEvenRow
  v trueParam = v (z.c/z.t^2)^2 ∨
    ∃ a : secondDVR q, primeToField (secondIdeal q) a = z.d ∧
      ∃ swap : Bool,
        let d := IsLocalRing.residue (secondDVR q) a
        2*W (secondY q) swap d ^ 2 +
          3*Q (secondY q) swap*V (secondY q) swap d = 0

theorem second_terminal_inertia (q : SecondActualPrime) (hq : secondGood q)
    (h : secondTerminalAlternative q) : Even (secondInertia q) := by
  rcases h with h|⟨a,_,swap,hr⟩
  · exact (second_no_square_order q hq secondOriginalEvenRow.c secondOriginalEvenRow.t h).elim
  exact second_terminal_root_even q swap (IsLocalRing.residue (secondDVR q) a) hr

/-- The normalized rows have slot order μ, f, s, η, X, U, a, b. -/
def secondTerminalRows (q : SecondActualPrime) (d : secondK q) (swap : Bool)
    (r : Fin 8 → secondK q) (β p C₀ D₀ : secondK q) : Prop :=
  let P := W (secondY q) swap d / Q (secondY q) swap
  let R := V (secondY q) swap d / Q (secondY q) swap
  2*r 1/3=0 ∧ -r 1+2*r 2=0 ∧ r 5-r 4/2=0 ∧
  -r 4/3+2*P*r 0/3=0 ∧ -2*p*r 1/3-r 3/3+p^2*r 2=0 ∧
  -8*r 6-2*r 1-3*p*r 2+C₀*r 0=0 ∧
  -8*r 6+r 7-2*r 1/3-p*r 1-2*p*r 2+r 3/2+D₀*r 0=0 ∧
  r 1*r 5-r 4*r 2-r 4^2/3+P*r 0*r 4+R*r 0^2+β/3=0

/-- Start at the unnormalized first-order slots and the raw β, before reducing.
The maximum and the implication for a surviving quadratic correction are proved
here. This theorem does not assert that the physical 11 rows have the displayed
8 initial forms. -/
theorem second_terminal_scale (q : SecondActualPrime) (hq : secondGood q)
    (d : secondDVR q) (hd : primeToField (secondIdeal q) d = secondOriginalEvenRow.d)
    (swap : Bool) (u : Fin 8 → PencilSource)
    (hu : u 0 = secondOriginalEvenRow.c/secondOriginalEvenRow.t^2) (hne : u 0 ≠ 0)
    (β : PencilSource)
    (hβ : β = 0 ∨ (swap = true ∧ ∃ A B k : PencilSource,
      secondV q A = secondV q (trueParam / u 0) ∧ secondV q B = secondV q (u 0) ∧
      secondV q k = 1 ∧ β = k*u 0*A^2/B)) :
    let ρ := IsLocalRing.residue (secondDVR q)
    ∃ (δ : PencilSource) (w : Fin 8 → secondDVR q) (b : secondDVR q),
      δ ≠ 0 ∧ (∀ j, primeToField (secondIdeal q) (w j) = u j / δ) ∧
      primeToField (secondIdeal q) b = β / δ^2 ∧
      ((∃ j, ρ (w j) ≠ 0) ∨ ρ b ≠ 0) ∧
      (∀ p C₀ D₀, secondTerminalRows q (ρ d) swap (ρ ∘ w) (ρ b) p C₀ D₀ →
        Even (secondInertia q)) := by
  let ρ := IsLocalRing.residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let v := secondV q
  have he : ∃ e : PencilSource, (e = 0 ∨ e = trueParam/u 0) ∧ v β = v e ^ 2 := by
    rcases hβ with h|⟨_,A,B,k,hA,hB,hk,h⟩
    · exact ⟨0,Or.inl rfl,by rw [h,map_zero,zero_pow (by decide : 2 ≠ 0)]⟩
    refine ⟨trueParam/u 0,Or.inr rfl,?_⟩
    rw [h]
    exact SecondPole.exchanged_beta v trueParam (u 0) A B k hne hA hB hk
  obtain ⟨e,he,hβe⟩ := he
  obtain ⟨δ,w,b,hδ,hw,hb,hmax,hw₁,hb₁⟩ :=
    SecondPole.normalize_max v i (primeToField_injective (secondIdeal q))
      (second_scalar_local_iff q) u hne e β hβe
  refine ⟨δ,w,b,hδ,hw,hb,hmax,?_⟩
  intro p C₀ D₀ h
  let r := ρ ∘ w
  let Y := secondY q
  let P := W Y swap (ρ d) / Q Y swap
  let R := V Y swap (ρ d) / Q Y swap
  obtain ⟨hf,hs,hu',hx,hη,ha,hb',hβ'⟩ := h
  obtain ⟨_,_,_,_,_,hform,hvanish⟩ := MF25.ReflectionSecondTerminal.terminal
    (r 6) (r 7) (r 1) (r 2) (r 4) (r 5) (r 3) (r 0) (ρ b) P R p C₀ D₀
    hf hs hu' hx hη ha hb' hβ'
  have hh : r 0 ≠ 0 := by
    intro hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hvanish hz
    rcases hmax with ⟨j,hj⟩|hj
    · apply hj
      change r j = 0
      fin_cases j <;> assumption
    exact hj h₈
  apply second_terminal_inertia q hq
  by_cases hzero : ρ b = 0
  · refine Or.inr ⟨d,hd,swap,?_⟩
    have hh' := neg_eq_zero.mp ((mul_eq_zero.mp (hform.symm.trans hzero)).resolve_right
      (pow_ne_zero _ hh))
    have hQ : Q Y swap ≠ 0 := leading_ne (physicalLabels_degree (A:=C₂) (secondIdeal q)).1 swap
    change 2*W Y swap (ρ d)^2+3*Q Y swap*V Y swap (ρ d) = 0
    calc
      _ = (2*P^2+3*R)*(Q Y swap)^2 := by unfold P R;field_simp
      _ = 0 := by rw [hh',zero_mul]
  left
  change v trueParam = v (secondOriginalEvenRow.c/secondOriginalEvenRow.t^2)^2
  rw [←hu]
  exact SecondPole.common_order v trueParam (u 0) e δ hne hδ he (hw₁ 0 hh) (hb₁ hzero)

#print axioms secondTerminalRows
#print axioms second_terminal_scale
#print axioms secondIdeal
#print axioms secondDVR
#print axioms secondK
#print axioms secondY
#print axioms second_no_square_order
#print axioms second_terminal_root_even
#print axioms secondTerminalAlternative
#print axioms second_terminal_inertia
end


end
end MultiplicationBudget.BReflection.Semilinear

