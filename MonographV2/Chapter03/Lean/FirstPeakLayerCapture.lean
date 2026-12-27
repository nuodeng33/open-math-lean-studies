import BReflection.OddResidue31
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import FirstPeakWeights
import FirstPeakPlace
import FirstPeakScalar

/-! The first-pencil square obstruction in the original odd residue field. Denominators in Y₂₉ are cleared before descent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 26000

variable {F : Type} [Field F] [CharZero F] (y : Fin 31 → F)
    (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) F))

abbrev Polys := MvPolynomial (Fin 31) ℚ
def radical : Polys :=
  C (-144)*X 29^2*X 28+
    (C (-15)*X 27^2+C (-120)*X 27*X 30*X 29+C 180*X 25*X 29+C 120*X 30^2*X 29^2)

theorem degree_radical : degreeOf 28 radical=1 := by
  have m : (C (-144)*X 29^2:Polys)≠0 :=
    mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ (X_ne_zero _))
  have n : degreeOf 28 (C (-144)*X 29^2*X 28:Polys)=1 := by
    rw [degreeOf_mul_eq m (X_ne_zero _),degreeOf_X_self,
      degreeOf_mul_eq (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ (X_ne_zero _)),
      degreeOf_C,degreeOf_X_pow_of_ne _ (by decide)]
  have add {p q : Polys} (a : degreeOf 28 p=0) (b : degreeOf 28 q=0) :
      degreeOf 28 (p+q)=0 := Nat.eq_zero_of_le_zero
        ((degreeOf_add_le _ _ _).trans (by rw [a,b];exact le_rfl))
  have mul {p q : Polys} (a : degreeOf 28 p=0) (b : degreeOf 28 q=0) :
      degreeOf 28 (p*q)=0 := Nat.eq_zero_of_le_zero
        ((degreeOf_mul_le _ _ _).trans (by rw [a,b]))
  have c (a : ℚ) : degreeOf 28 (C a : Polys)=0 := degreeOf_C _ _
  have x (a : Fin 31) (e : (28:Fin 31)≠a) : degreeOf 28 (X a : Polys)=0 :=
    degreeOf_X_of_ne e
  have y (a : Fin 31) (e : (28:Fin 31)≠a) : degreeOf 28 (X a^2 : Polys)=0 :=
    degreeOf_X_pow_of_ne 2 e
  have p := mul (c (-15)) (y 27 (by decide))
  have q := mul (mul (mul (c (-120)) (x 27 (by decide))) (x 30 (by decide))) (x 29 (by decide))
  have r := mul (mul (c 180) (x 25 (by decide))) (x 29 (by decide))
  have s := mul (mul (c 120) (y 30 (by decide))) (y 29 (by decide))
  have tail := add (add (add p q) r) s
  rw [radical,degreeOf_add_eq_of_degreeOf_lt (tail.trans_lt (by rw [n];decide)),n]

include hy ho in
theorem odd_nonsquare (p : Polys) (hp : degreeOf 28 p=1) : ¬IsSquare (aeval y p) := by
  let E := IntermediateField.adjoin ℚ (Set.range y)
  let _ : FiniteDimensional E F := .of_finrank_pos ho.pos
  have nz : p≠0 := ne_zero_of_degreeOf_ne_zero (hp.trans_ne one_ne_zero)
  have inj : Function.Injective (aeval y : Polys →ₐ[ℚ] F) := hy
  have wn : aeval y p≠0 := (map_ne_zero_iff _ inj).mpr nz
  have mem : aeval y p ∈ E := (IntermediateField.mem_adjoin_range_iff ℚ y _).mpr
    ⟨p,1,by rw [map_one,div_one]⟩
  intro s
  obtain ⟨z,hz⟩ := square_descends_odd_extension E F ho (⟨aeval y p,mem⟩ : E) s
  have e : aeval y p=(z:F)*(z:F) := congrArg (fun t : E => (t:F)) hz
  obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_range_iff ℚ y _).mp z.property
  rw [h] at e
  have bn : aeval y b≠0 := by intro q;rw [q,div_zero,mul_zero] at e;exact wn e
  have an : aeval y a≠0 := by intro q;rw [q,zero_div,mul_zero] at e;exact wn e
  have r : p*(b*b)=a*a := by
    apply inj
    rw [map_mul,map_mul,map_mul,e,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero bn bn)]
  have kb := (map_ne_zero_iff _ inj).mp bn
  have ka := (map_ne_zero_iff _ inj).mp an
  have l := congrArg (degreeOf 28) r
  rw [degreeOf_mul_eq nz (mul_ne_zero kb kb),degreeOf_mul_eq kb kb,degreeOf_mul_eq ka ka,hp] at l
  omega

include hy ho in
theorem no_square (t : F) (n : y 29≠0) :
    let m := y 27/y 29
    972*(t-(2*y 30-m)/18)^2≠
      -48*y 28-5*m^2-40*m*y 30+60*(y 25/y 29)+40*y 30^2 := by
  dsimp only
  intro e
  apply odd_nonsquare y hy ho radical degree_radical
  refine ⟨3*((18*t-2*y 30)*y 29+y 27),?_⟩
  simp only [radical,map_add,map_mul,map_pow,aeval_X,aeval_C]
  norm_num
  linear_combination (norm := (field_simp;ring)) -3*(y 29)^2*e

#print axioms degree_radical
#print axioms odd_nonsquare
#print axioms no_square
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! The fourth-slot quotient and the four independent coefficients descend before applying the odd-inertia obstruction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial Semilinear StagesB MF25.BGenericSquare PencilTwist IsLocalRing Tail
local instance : Algebra PencilField PencilSource := pencilAlgebra familyOne familyOne_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyOne familyOne_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyOne familyOne_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyOne familyOne_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

open scoped Classical
local notation "C₁" => FirstOriginalIntegral
local instance : IsDedekindDomain C₁ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₁
local instance : IsFractionRing C₁ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource



variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K}

omit [CharZero K] in
theorem physical_read (hs : supports A.valuation q σ) (j : Fin 31) :
    reads A (constants K j) (restrictResidue hs (peakY q j)) := by
  let a := algebraMap PencilBase (peakDVR q) (C (vars 31 j))
  have e : ((residueLift hs a : A):K)=constants K j := by
    rw [lift_value]
    change σ (primeToField (peakIdeal q)
      (algebraMap PencilBase (Localization.AtPrime (peakIdeal q)) (C (vars 31 j))))=_
    rw [primeToField_base]
    exact on_base K familyOne familyOne_injective σ _
  let _ := lift_local hs
  have r : restrictResidue hs (peakY q j)=residue A (residueLift hs a) :=
    ResidueField.lift_residue_apply ((residue A).comp (residueLift hs)) a
  rw [r,←e]
  exact read_scalar _

omit [CharZero K] in
theorem physical_ratio (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hc : CenteredAtZero A.valuation) (j : Fin 31) :
    reads A (constants K j/constants K 29)
      (restrictResidue hs (peakY q j/peakY q 29)) := by
  have k : vars 31 29≠0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (P 31) (L 31))).mpr (MvPolynomial.X_ne_zero _)
  have un : A.valuation (constants K 29)=1 := hc.unit _ k
  have nz := A.valuation.ne_zero_iff.mp (un.trans_ne one_ne_zero)
  have n : peakY q 29≠0 := (odd_labels q hf).1.ne_zero _
  have v : A.valuation (constants K j/constants K 29)≤1 := by
    rw [map_div₀,un,div_one]
    exact (physical_read hs j).1
  have h := (reads.of_le v).mul (physical_read hs 29)
  rw [div_mul_cancel₀ _ nz] at h
  rw [map_div₀]
  exact ⟨v,(eq_div_iff ((map_ne_zero_iff _ (restrictResidue hs).injective).mpr n)).mpr
    (h.2.symm.trans (physical_read hs j).2)⟩

theorem fourth_read {ρ : K} (hs : supports A.valuation q σ)
    (h : (inputAt (original K σ) ρ).f=1)
    (b : A.valuation ((inputAt (original K σ) ρ).t/ρ^2)≤1) :
    ∃ t : peakK q, reads A ((inputAt (original K σ) ρ).t/ρ^2) (restrictResidue hs t) := by
  let z := coordinate 6/coordinate 3
  have e : ρ^6*σ (coordinate 3)=1 := (source_grade σ ρ 3).symm.trans h
  have t : (inputAt (original K σ) ρ).t=ρ^8*σ (coordinate 6) := source_grade σ ρ 6
  have m : σ z=(inputAt (original K σ) ρ).t/ρ^2 := by
    have nr : ρ≠0 := by intro a;rw [a] at e;norm_num at e
    rw [t,show z=coordinate 6/coordinate 3 from rfl,map_div₀,div_eq_mul_inv,
      inv_eq_of_mul_eq_one_left e]
    field_simp
  obtain ⟨u,hu⟩ := captures hs z (m.symm ▸ b)
  rw [m] at hu
  exact ⟨u,b,hu.symm⟩

#print axioms physical_read
#print axioms physical_ratio
#print axioms fourth_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
