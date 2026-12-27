import SecondPoleLinkPeakSixGrowth
import SecondPoleLinkPeakPolarBands
import SecondPoleLinkPeakSixRange
import SecondPoleLinkPeakMixedOrigin
import SecondPoleLinkPeakPlaces
import FirstPeakSixFork
import SecondPoleLinkPeakUpperOffset
import SecondPoleLinkShiftTEnd
import SecondPoleLinkPeakWideFrame

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakObstruction (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]

/-- Cleared simultaneous linear and terminal obstructions, with the
four coefficients carrying the second parameter set to zero. -/
def cleared {F : Type} [CommRing F] (y : Fin 31→F) :=
  (4*y 28*y 29-5*y 25)*
   (-14*y 28^2*y 29^2+20*y 28*y 25*y 29-5*y 25^2+12*y 24*y 29^2-15*y 21*y 29)

theorem cleared_ne : (cleared MvPolynomial.X : MvPolynomial (Fin 31) ℚ)≠0 := by
  intro h
  let y : Fin 31→ℚ := fun i=>if i=28 ∨ i=29 then 1 else 0
  have v := congrArg (MvPolynomial.aeval y) h
  norm_num [cleared,y] at v

omit [CharZero K] in
theorem reduced_relation (x : Fin 9→K) (y : Fin 31→K)
    (a : y 30=0) (b : y 27=0) (d : y 26=0) (e : y 23=0) :
    relation (code x y 0)=3888*(4*y 28-5*y 25)*
      (-14*y 28^2+20*y 28*y 25-5*y 25^2+12*y 24-15*y 21) := by
  simp only [relation,PolarLayer.code,a,b,d,e]
  ring

theorem generic (t y : Fin 31→K) (h : AlgebraicIndependent ℚ t)
    (a : y 30=0) (b : y 27=0) (d : y 26=0) (e : y 23=0)
    (m : y 28=t 28) (p : y 25=t 25/t 29) (i : y 24=t 24) (l : y 21=t 21/t 29) :
    Generic y := by
  have aeval : Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin 31) ℚ→ₐ[ℚ] K) := h
  have hn : cleared t≠0 := by
    simpa only [cleared,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,MvPolynomial.aeval_X]
      using (map_ne_zero_iff _ aeval).mpr cleared_ne
  have z := h.ne_zero 29
  constructor
  · intro j
    rw [linearForm,a,b,m,p] at j
    apply left_ne_zero_of_mul hn
    linear_combination (norm := (field_simp;ring)) (-(t 29)/12)*j
  intro x f
  rw [reduced_relation x y a b d e,m,p,i,l] at f
  apply hn
  unfold cleared
  linear_combination (norm := (field_simp;ring)) ((t 29)^3/3888)*f

omit [CharZero K] in
theorem ratios_generic (A : ValuationSubring K) [CharZero (ResidueField A)]
    [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
    (z : Fin 31→K)
    (he : ∀ j, MultiplicationBudget.StagesB.dst₂ j%2=0 → z j=constants K j)
    (hs : ∀ j, MultiplicationBudget.StagesB.dst₂ j%2=1 → A.valuation (z j)<1) :
    Generic (red A ∘ Labels.ratios z) := by
  let m := Labels.ratios z
  let t : Fin 31→ResidueField A := fun i=>red A (constants K i)
  have a : AlgebraicIndependent ℚ t := residual_labels hc
  have u : z 29=constants K 29 := he _ (by decide)
  have v : A.valuation (z 29)=1 := by rw [u,unit_coeff hc]
  have n : z 29≠0 := A.valuation.ne_zero_iff.mp (v.trans_ne one_ne_zero)
  have odd (i : Fin 31) (hi : i.val%2≠0) (e : z i=constants K i) :
      red A (m i)=t i/t 29 := by
    have b : A.valuation (m i)≤1 := by
      rw [show m i=z i/z 29 from ite_eq_right hi,map_div₀,e,unit_coeff hc,v,div_one]
    apply (eq_div_iff (a.ne_zero 29)).mpr
    change _ * red A (constants K 29)=red A (constants K i)
    rw [←u,←red_mul b v.le,show m i=z i/z 29 from ite_eq_right hi,div_mul_cancel₀ _ n,e]
  have small (i : Fin 31) (hi : MultiplicationBudget.StagesB.dst₂ i%2=1) :
      red A (m i)=0 := by
    have s : A.valuation (m i)<1 := by
      unfold m Labels.ratios
      split
      · exact hs i hi
      rw [map_div₀,v,div_one]
      exact hs i hi
    exact (red_vanish s.le).mpr s
  exact generic t (red A ∘ m) a (small 30 (by decide)) (small 27 (by decide))
    (small 26 (by decide)) (small 23 (by decide)) (congrArg (red A) (he 28 (by decide)))
    (odd 25 (by decide) (he _ (by decide))) (congrArg (red A) (he 24 (by decide)))
    (odd 21 (by decide) (he _ (by decide)))

#print axioms cleared
#print axioms cleared_ne
#print axioms reduced_relation
#print axioms generic
#print axioms ratios_generic
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixPole1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixPole2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixPole3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixPole4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixPole5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixPole6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixPole7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixPole8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixPole9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing

variable {Ω : Type} [Field Ω] [CharZero Ω]


variable [IsAlgClosed Ω] (f : PencilSource→+*Ω)

/-- With integral normalized t the constant cannot have a pole,
even before imposing odd inertia on the original place. -/
theorem second_peak_six_pole (q : SecondActualPrime)
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1)
    (ht : U.valuation (secondPeakInputAt f Z B).t.fst≤1)
    (hk : 1<U.valuation (secondPeakInputAt f Z B).c.fst) :
    False := by
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero U.valuation := second_peak_center_above f q U hu
  let _ : CharZero (ResidueField U) := residual_charZero hc
  let z := f ∘ secondOriginalTargetLabels
  let v := U.valuation
  let w := secondPeakInputAt f Z B
  have labels (j : Fin 31) : v (z j)≤1 := (hu.le_one _).mpr (second_target_integral q j)
  have exactLabel (j : Fin 31) (e : dst₂ j%2=0) : z j=f (secondTrueY j) := by
    change f (secondOriginalTargetLabels j)=_
    rw [secondOriginalTargetLabels,MultiplicationBudget.StagesB.scale,e,pow_zero,mul_one]
  have unit : v (z 29)=1 := by
    rw [exactLabel 29 (by decide)]
    exact (hu.eq_one _).mpr (secondAdic_trueLabels_unit q 29)
  have tiny (j : Fin 31) (e : dst₂ j%2=1) : v (z j)<1 := by
    apply (hu.lt_one _).mpr
    rw [secondV,secondAdic_target_exact,e,pow_one]
    exact secondAdic_trueParam_small q
  obtain ⟨ρ,hr⟩ := IsAlgClosed.exists_pow_nat_eq Z (by decide : 0<2)
  have hn : ρ≠0 := fun e=>hZ (by rw [←hr,e,sq,zero_mul])
  have hr' : v ρ<1 := peak_take_root 2 (by rw [←map_pow,hr];exact hs)
  have vf : v w.f.fst=1 := by rw [show w.f.fst=1 from hf,map_one]
  obtain ⟨live,small⟩ := h.polar_entries hc ha vf ht hk
  have M : PolarFinite.Physical U z ρ B w := by
    refine ⟨?_,hn,hr',labels,unit,?_,hf,hk,?_⟩
    · rw [hr];exact h
    · rw [JetFinite.direction,hr];exact live
    rw [JetFinite.direction,hr]
    exact small
  have et (j : Fin 31) (e : dst₂ j%2=0) : z j=constants Ω j := by
    rw [exactLabel j e]
    change f (baseEmbedding familyTwo familyTwo_injective (C (vars 31 j)))=
      f (fieldEmbedding familyTwo familyTwo_injective (algebraMap PencilBase PencilField (C (vars 31 j))))
    rw [fieldEmbedding_poly]
  exact M.forbidden (PolarFinite.ratios_generic U hc z et tiny) hc

theorem second_six_scaled_t (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (U : ValuationSubring Ω) (hu : PeakOver (secondV q) f U.valuation)
    {Z B : Ω} (hZ : Z≠0) (hs : U.valuation Z<1)
    (root : Z^3=(f secondOriginalEvenRow.f)⁻¹)
    (h : PeakData U.valuation (secondPeakTargetAt f Z B) (secondPeakInputAt f Z B))
    (ha : U.valuation (secondPeakInputAt f Z B).a.fst<1)
    (hf : (secondPeakInputAt f Z B).f.fst=1) :
    1<U.valuation (secondPeakInputAt f Z B).t.fst := by
  by_contra! ht
  rcases le_or_gt (U.valuation (secondPeakInputAt f Z B).c.fst) 1 with hk|hk
  · exact second_peak_six_compact f q ho U hu hZ hs root h ha hf ht hk
  exact second_peak_six_pole f q U hu hZ hs h ha hf ht hk

def secondSteepSixPeak (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let v := secondV q
  secondSixPeak q ∧ (v z.f)^4 < (v z.t)^3

theorem second_six_steep (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSteepSixPeak q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let z := secondOriginalEvenRow
  let v := secondV q
  obtain ⟨U,A,B,hu,hA,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  let V := U.valuation
  have hp : 0<V (f z.f) := zero_lt_one.trans ((hu.one_lt _).mpr h.1)
  have er : V A^3=(V (f z.f))⁻¹ := by rw [←map_pow,hA,map_inv₀]
  refine ⟨h,?_⟩
  by_contra! e
  apply (second_six_scaled_t f q ho U hu h₀ h₁ hA H ha hf).not_ge
  change V (A^4*f z.t)≤1
  have ht : V (f z.t)^3≤V (f z.f)^4 := by
    rw [←map_pow,←map_pow,←map_pow,←map_pow,hu.le,map_pow,map_pow]
    exact e
  apply peak_take_weak_root (by decide : (3:ℕ)≠0)
  rw [map_mul,map_pow,mul_pow,←pow_mul,show 4*3=3*4 by decide,pow_mul,er,
    inv_pow,mul_comm,←div_eq_mul_inv]
  exact (div_le_one₀ (pow_pos hp _)).mpr ht

open scoped Classical in
theorem second_six_final_cut (ι : Fintype SecondActualPrime) :
    (secondOddPoles ι).filter secondSixPeak=(secondOddPoles ι).filter secondSteepSixPeak := by
  ext q
  rw [Finset.mem_filter,Finset.mem_filter]
  exact and_congr_right fun hq => ⟨second_six_steep q ((mem_secondOddPoles ι q).mp hq).2,
    fun h=>h.1⟩

open scoped Classical in
theorem I₂_mod_steep_regions (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSteepSixPeak).card+(S.filter secondEightPeak).card)%2 := by
  have e := I₂_mod_four_regions ι
  dsimp only at e
  rw [second_six_final_cut] at e
  exact e

#print axioms second_peak_six_pole
#print axioms second_six_scaled_t
#print axioms secondSteepSixPeak
#print axioms second_six_steep
#print axioms second_six_final_cut
#print axioms I₂_mod_steep_regions

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixReduction1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixReduction2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixReduction3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixReduction4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixReduction5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixReduction6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixReduction7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixReduction8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixReduction9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- Necessary alternatives stated in original coordinates, without
retaining the valuation extension used for the physical chart. -/
theorem second_six_fork (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) :
    let z := secondOriginalEvenRow
    peakSixFork (secondV q) z.f z.t z.s z.c := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  let z := secondOriginalEvenRow
  obtain ⟨U,A,B,hu,hr,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  have ht := second_six_scaled_t f q ho U hu h₀ h₁ hr H ha hf
  have hc := second_peak_center_above f q U hu
  exact hu.six_fork z.f z.t z.s z.c (peak_six_magnitude _ _ _ _ _ A hr h₀ ht
    (H.six_wide hc ha hf ht))

def secondSixMiddle (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondSteepSixPeak q ∧ v (z.f^2*(z.c/z.t^2)^3)<1 ∧
    v (z.f^2*(z.t/z.c)^3)<1 ∧ v (z.c*z.s/(z.f*z.t^2))=1

def secondSixUpper (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondSteepSixPeak q ∧ v (z.f^2*(z.c/z.t^2)^3)<1 ∧
    v (z.t^2/(z.s*z.f))=1 ∧ v (3*(z.t^2/(z.s*z.f))+1)<1

theorem second_six_roots (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSixMiddle q ∨ secondSixUpper q := by
  have j := second_six_steep q ho h
  obtain ⟨p,r|r⟩ := second_six_fork q ho h
  · exact Or.inl ⟨j,p,r⟩
  exact Or.inr ⟨j,p,r⟩

theorem second_six_separate (q : SecondActualPrime)
    (m : secondSixMiddle q) (u : secondSixUpper q) : False := by
  let z := secondOriginalEvenRow
  let v := secondV q
  have p : v (z.c*z.s/(z.f*z.t^2))=1 := m.2.2.2
  have k : v (z.t^2/(z.s*z.f))=1 := u.2.2.1
  have f0 : z.f≠0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.1.1.1).ne'
  have t0 : z.t≠0 := by
    intro e
    rw [e,zero_pow (by decide),zero_div,map_zero] at k
    exact zero_ne_one k
  have d : z.s≠0 := by
    intro e
    rw [e,zero_mul,div_zero,map_zero] at k
    exact zero_ne_one k
  have c0 : z.c≠0 := by
    intro e
    rw [e,zero_mul,zero_div,map_zero] at p
    exact zero_ne_one p
  have c : v (z.c/z.f^2)=1 := by
    rw [show z.c/z.f^2=z.c*z.s/(z.f*z.t^2)*(z.t^2/(z.s*z.f)) by field_simp,
      map_mul,p,k,one_mul]
  have e : v (z.t^3/z.f^4)<1 := by
    rw [show z.t^3/z.f^4=z.f^2*(z.t/z.c)^3*(z.c/z.f^2)^3 by field_simp,
      map_mul,map_pow,c,one_pow,mul_one]
    exact m.2.2.1
  rw [map_div₀,map_pow,map_pow,div_lt_one₀ (pow_pos (zero_lt_one.trans m.1.1.1) _)] at e
  exact m.1.2.not_ge e.le

open scoped Classical in
theorem I₂_mod_six_fork (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      ((S.filter secondSixMiddle).card+(S.filter secondSixUpper).card)+
      (S.filter secondEightPeak).card)%2 := by
  let S := secondOddPoles ι
  have step : (S.filter secondSixPeak).card=
      (S.filter secondSixMiddle).card+(S.filter secondSixUpper).card := by
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : secondSixPeak q
    · rcases second_six_roots q ((mem_secondOddPoles ι q).mp hq).2 h with m|u
      · have hn : ¬secondSixUpper q := second_six_separate q m
        simp [h,m,hn]
      have hn : ¬secondSixMiddle q := fun m=>second_six_separate q m u
      simp [h,hn,u]
    have n : ¬secondSixMiddle q := fun m=>h m.1.1
    have k : ¬secondSixUpper q := fun m=>h m.1.1
    simp [h,n,k]
  dsimp only [S] at step ⊢
  rw [←step]
  exact I₂_mod_four_regions ι

#print axioms second_six_fork
#print axioms secondSixMiddle
#print axioms secondSixUpper
#print axioms second_six_roots
#print axioms second_six_separate
#print axioms I₂_mod_six_fork

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakSixMiddle1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakSixMiddle2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakSixMiddle3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakSixMiddle4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakSixMiddle5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakSixMiddle6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakSixMiddle7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakSixMiddle8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakSixMiddle9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- Complete the comparison on the original pencil. The extension
enters only in the proof of strict inequalities and equality of norms. -/
theorem second_six_middle (q : SecondActualPrime) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : secondSixMiddle q := by
  let Ω := AlgebraicClosure PencilSource
  let f := algebraMap PencilSource Ω
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  let z := secondOriginalEvenRow
  obtain ⟨U,A,B,hu,hr,h₀,h₁,_,_,H,ha,hf,_⟩ := second_peak_sixth f q h
  have ht := second_six_scaled_t f q ho U hu h₀ h₁ hr H ha hf
  have hc := second_peak_center_above f q U hu
  obtain ⟨i,_,k⟩ := H.six_middle hc ha hf ht
  let v := U.valuation
  let T := A^4*f z.t
  let S := A^5*f z.s
  let D := A^6*f z.c
  change 1<v T at ht
  change v T<v D at i
  change v D*v S=v T^2 at k
  have p := zero_lt_one.trans ht
  have p2 := pow_pos p 2
  obtain ⟨_,a,b,_⟩ := peak_six_ratios (f z.f) (f z.t) (f z.s) (f z.c) A hr h₀
  refine ⟨second_six_steep q ho h,(second_six_fork q ho h).1,?_,?_⟩
  · apply (hu.lt_one _).mp
    simp only [map_mul f,map_pow f,map_div₀ f]
    rw [a,map_pow,map_div₀]
    exact pow_lt_one₀ zero_le ((div_lt_one₀ (p.trans i)).mpr i) (by decide)
  apply (hu.eq_one _).mp
  simp only [map_mul f,map_pow f,map_div₀ f]
  rw [b]
  change v (D*S/T^2)=1
  rw [map_div₀,map_mul,map_pow,k,div_self p2.ne']

open scoped Classical in
theorem I₂_mod_six_middle (ι : Fintype SecondActualPrime) :
    let S := secondOddPoles ι
    I₂ ι % 2=((S.filter secondLowPeak).card+(S.filter secondTenPeak).card+
      (S.filter secondSixMiddle).card+(S.filter secondEightPeak).card)%2 := by
  let S := secondOddPoles ι
  have k : S.filter secondSixPeak=S.filter secondSixMiddle := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right fun hq =>
      ⟨second_six_middle q ((mem_secondOddPoles ι q).mp hq).2,fun h=>h.1.1⟩
  dsimp only [S] at k ⊢
  rw [←k]
  exact I₂_mod_four_regions ι

theorem second_six_band {q : SecondActualPrime} (h : secondSixMiddle q) : secondSixBand q :=
  ⟨h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2⟩

theorem second_wide_model (q : SecondActualPrime) (hq : secondGood q) (ho : Odd (secondInertia q))
    (h : secondSixPeak q) : ∃ d : SecondWide q, d.Valid :=
  second_wide_exists q hq (second_six_band (second_six_middle q ho h))

#print axioms second_six_band
#print axioms second_wide_model
#print axioms second_six_middle
#print axioms I₂_mod_six_middle

end
end MultiplicationBudget.BReflection.Semilinear
