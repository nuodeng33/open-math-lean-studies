import SecondPoleLinkPeakDirectionPhysical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import SecondPoleLinkPeakDirectionHom

/- Extend once to an algebraically closed field. The three forbidden-square
tests apply only to specified original ratios, never to arbitrary elements
of the enlarged residue field. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
variable {K F Γ Δ : Type} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

theorem extend_place (V : Valuation K Γ) (L : Type) [Field L] [Algebra K L] :
    ∃ W : ValuationSubring L,V.HasExtension W.valuation := by
  let m := (algebraMap K L).comp V.valuationSubring.subtype
  obtain ⟨W,hw,hl⟩ := IsLocalRing.exists_factor_valuationRing m
  let u := m.codRestrict W.toSubring hw
  refine ⟨W,Valuation.HasExtension.ofComapInteger ?_⟩
  ext x
  change W.valuation (algebraMap K L x)≤1 ↔ V x≤1
  constructor
  · intro b
    by_contra! h
    have p := zero_lt_one.trans h
    have nz := (map_ne_zero V).mp p.ne'
    have small : V x⁻¹<1 := by rw [map_inv₀];exact (inv_lt_one₀ p).mpr h
    let d : V.valuationSubring := ⟨x⁻¹,small.le⟩
    have bad : ¬IsUnit d := (Valuation.mem_maximalIdeal_iff K V).mpr small
    apply bad
    apply isUnit_of_map_unit u d
    rw [W.valuation_eq_one_iff]
    refine le_antisymm (W.valuation_le_one _) ?_
    refine le_trans ?_ (mul_le_of_le_one_right zero_le b)
    change 1≤W.valuation (algebraMap K L x⁻¹)*W.valuation (algebraMap K L x)
    rw [←map_mul,←map_mul,inv_mul_cancel₀ nz,map_one,map_one]
  intro hx
  exact W.valuation_le_one (u ⟨x,hx⟩)

theorem avoids_map (V : Valuation K Γ) (W : Valuation F Δ) [V.HasExtension W]
    {x : K} {c : ℤ} (h : avoids V x c) : avoids W (algebraMap K F x) c := by
  intro u hu m b
  let t : V.valuationSubring := ⟨x,(Valuation.HasExtension.val_map_le_one_iff V W x).mp
    (by rw [←hu];exact u.property)⟩
  have k : algebraMap V.valuationSubring W.valuationSubring t=u := Subtype.ext hu.symm
  have q := (algebraMap (ResidueField V.valuationSubring)
    (ResidueField W.valuationSubring)).injective.ne (h t rfl m b)
  rw [map_pow,map_add,map_mul,map_intCast,map_intCast,map_intCast,
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap V W,k] at q
  exact q

theorem Tests.mapUp (V : Valuation K Γ) (W : Valuation F Δ) [V.HasExtension W]
    {a b c : K} (h : Tests V a b c) :
    Tests W (algebraMap K F a) (algebraMap K F b) (algebraMap K F c) := by
  have q := avoids_map V W h.discriminant
  have r := avoids_map V W h.three
  rw [map_div₀] at q r
  exact ⟨q,r,avoids_map V W h.six⟩

#print axioms extend_place
#print axioms avoids_map
#print axioms Tests.mapUp

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Exact expansion of the first three rows needed for a determinant without u.
Keeping integer coefficients lets us reduce the identity at any integral chart. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open MultiplicationBudget.BReflection.Balanced (termEval_explicit)

structure PowerTerm where
  coeff : ℤ
  a : ℕ
  l : ℕ
  d : ℕ
  x : ℕ
  f : ℕ
  t : ℕ
  u : ℕ
  s : ℕ
  c : ℕ
  w : ℕ
  b : ℕ
  g : ℕ
  r : ℕ
  deriving DecidableEq

def powerTerm (j : Fin 11) (t : Term) : PowerTerm :=
  ⟨t.c,powerA j t,powerL j t,t.e 0,t.e 1,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,t.e 9,t.e 10⟩

variable {K : Type} [CommRing K]

def powerValue (A L : K) (z : Fin 11→K) (m : PowerTerm) : K :=
  A^m.a*L^m.l*((m.coeff:K)*z 0^m.d*z 1^m.x*z 2^m.f*z 3^m.t*z 4^m.u*z 5^m.s*
    z 6^m.c*z 7^m.w*z 8^m.b*z 9^m.g*z 10^m.r)

theorem powerTerms (A L : K) (z : Fin 11→K) (j : Fin 11) :
    liftRow A L z j=(((polys j).map (powerTerm j)).map (powerValue A L z)).sum := by
  rw [liftRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [liftTerm,termEval_explicit]
  rfl

#print axioms powerTerm
#print axioms powerValue
#print axioms powerTerms

def detBase (A L : K) (z : Fin 11→K) : K :=
  -1296*A^4*L*z 7 +
  12960*A^2*z 0*z 7 +
  6480*A^2*z 1*z 7 +
  31104*A^4*L^2*z 8 +
  518400*A^2*L*z 0*z 8 +
  -311040*z 0^2*z 8 +
  259200*A^2*L*z 1*z 8 +
  -311040*z 0*z 1*z 8 +
  -51840*z 1^2*z 8

#print axioms detBase

def detOne (A L : K) (z : Fin 11→K) : K :=
  -8640*A^7*L^3 +
  31104*A^5*L^2*z 0 +
  259200*A^3*L*z 0^2 +
  -103680*A*z 0^3 +
  15552*A^5*L^2*z 1 +
  259200*A^3*L*z 0*z 1 +
  -155520*A*z 0^2*z 1 +
  86400*A^3*L*z 1^2 +
  -103680*A*z 0*z 1^2 +
  -20736*A*z 1^3 +
  -3456*A^4*L^2*z 2 +
  -15552*A^2*L*z 0*z 2 +
  5184*z 0^2*z 2 +
  -38880*A^2*L*z 1*z 2 +
  12960*z 0*z 1*z 2 +
  4320*z 1^2*z 2 +
  -864*A*L*z 2^2 +
  -2592*z 1*z 5

#print axioms detOne

def detThree (A L : K) (z : Fin 11→K) : K :=
  -1512*A^7*L^2*z 7 +
  124416*A^5*L*z 0*z 7 +
  -123120*A^3*z 0^2*z 7 +
  -16200*A^5*L*z 1*z 7 +
  -97200*A^3*z 0*z 1*z 7 +
  -32400*A^3*z 1^2*z 7 +
  -10800*A^4*L*z 2*z 7 +
  12960*A^2*z 0*z 2*z 7 +
  6480*A^2*z 1*z 2*z 7 +
  -324*A*z 2^2*z 7 +
  276480*A^7*L^3*z 8 +
  3079296*A^5*L^2*z 0*z 8 +
  -7464960*A^3*L*z 0^2*z 8 +
  1555200*A*z 0^3*z 8 +
  -1555200*A^5*L^2*z 1*z 8 +
  -2695680*A^3*L*z 0*z 1*z 8 +
  1244160*A*z 0^2*z 1*z 8 +
  345600*A^3*L*z 1^2*z 8 +
  518400*A*z 0*z 1^2*z 8 +
  103680*A*z 1^3*z 8 +
  -304128*A^4*L^2*z 2*z 8 +
  886464*A^2*L*z 0*z 2*z 8 +
  -88128*z 0^2*z 2*z 8 +
  349920*A^2*L*z 1*z 2*z 8 +
  -64800*z 0*z 1*z 2*z 8 +
  -21600*z 1^2*z 2*z 8 +
  -24192*A*L*z 2^2*z 8 +
  12960*z 1*z 5*z 8 +
  126144*A^3*L*z 0*z 9 +
  -88128*A*z 0^2*z 9 +
  -30240*A^3*L*z 1*z 9 +
  -64800*A*z 0*z 1*z 9 +
  -21600*A*z 1^2*z 9 +
  -10368*A^2*L*z 2*z 9 +
  5184*z 0*z 2*z 9 +
  3456*z 1*z 2*z 9 +
  12960*A*z 1*z 10

#print axioms detThree

def detSlope (A L : K) (z : Fin 11→K) : K :=
  6480*A^2*z 7 +
  259200*A^2*L*z 8 +
  -311040*z 0*z 8 +
  -155520*z 1*z 8 +
  7776*z 9

#print axioms detSlope

theorem det_original_0 (A L : K) (z : Fin 11→K) :
    liftRow A L z 0=A*detBase A L z+1728*z 2*z 9 := by
  have h : (polys 0).map (powerTerm 0)=[
    ⟨-1296,5,1,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨12960,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨6480,3,0,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨31104,5,2,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,3,1,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨259200,3,1,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-51840,1,0,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨1728,0,0,0,0,1,0,0,0,0,0,0,1,0⟩] := by decide +kernel
  rw [powerTerms,h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,powerValue,
    pow_zero,pow_one,mul_one,one_mul,add_zero,Int.cast_neg,Int.cast_ofNat]
  unfold detBase
  ring

#print axioms det_original_0

theorem det_original_1 (A L : K) (z : Fin 11→K) :
    liftRow A L z 1=detOne A L z+2592*z 2*z 4 := by
  have h : (polys 1).map (powerTerm 1)=[
    ⟨-8640,7,3,0,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨31104,5,2,1,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,3,1,2,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
    ⟨15552,5,2,0,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨259200,3,1,1,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨-155520,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
    ⟨86400,3,1,0,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,1,0,1,2,0,0,0,0,0,0,0,0,0⟩,
    ⟨-20736,1,0,0,3,0,0,0,0,0,0,0,0,0⟩,
    ⟨-3456,4,2,0,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-15552,2,1,1,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨5184,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
    ⟨-38880,2,1,0,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨12960,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨4320,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
    ⟨-864,1,1,0,0,2,0,0,0,0,0,0,0,0⟩,
    ⟨2592,0,0,0,0,1,0,1,0,0,0,0,0,0⟩,
    ⟨-2592,0,0,0,1,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
  rw [powerTerms,h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,powerValue,
    pow_zero,pow_one,mul_one,one_mul,add_zero,Int.cast_neg,Int.cast_ofNat]
  unfold detOne
  ring

#print axioms det_original_1

theorem det_original_3 (A L : K) (z : Fin 11→K) :
    liftRow A L z 3=detThree A L z+(7776*z 8*z 2+A*detSlope A L z)*z 4 := by
  have h : (polys 3).map (powerTerm 3)=[
    ⟨-1512,7,2,0,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨124416,5,1,1,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-123120,3,0,2,0,0,0,0,0,0,1,0,0,0⟩,
    ⟨-16200,5,1,0,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-97200,3,0,1,1,0,0,0,0,0,1,0,0,0⟩,
    ⟨-32400,3,0,0,2,0,0,0,0,0,1,0,0,0⟩,
    ⟨-10800,4,1,0,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨12960,2,0,1,0,1,0,0,0,0,1,0,0,0⟩,
    ⟨6480,2,0,0,1,1,0,0,0,0,1,0,0,0⟩,
    ⟨-324,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨6480,3,0,0,0,0,0,1,0,0,1,0,0,0⟩,
    ⟨276480,7,3,0,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨3079296,5,2,1,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-7464960,3,1,2,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨1555200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
    ⟨-1555200,5,2,0,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨-2695680,3,1,1,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨1244160,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
    ⟨345600,3,1,0,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨518400,1,0,1,2,0,0,0,0,0,0,1,0,0⟩,
    ⟨103680,1,0,0,3,0,0,0,0,0,0,1,0,0⟩,
    ⟨-304128,4,2,0,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨886464,2,1,1,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨-88128,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
    ⟨349920,2,1,0,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-64800,0,0,1,1,1,0,0,0,0,0,1,0,0⟩,
    ⟨-21600,0,0,0,2,1,0,0,0,0,0,1,0,0⟩,
    ⟨-24192,1,1,0,0,2,0,0,0,0,0,1,0,0⟩,
    ⟨259200,3,1,0,0,0,0,1,0,0,0,1,0,0⟩,
    ⟨-311040,1,0,1,0,0,0,1,0,0,0,1,0,0⟩,
    ⟨-155520,1,0,0,1,0,0,1,0,0,0,1,0,0⟩,
    ⟨7776,0,0,0,0,1,0,1,0,0,0,1,0,0⟩,
    ⟨12960,0,0,0,1,0,0,0,1,0,0,1,0,0⟩,
    ⟨126144,3,1,1,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-88128,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
    ⟨-30240,3,1,0,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-64800,1,0,1,1,0,0,0,0,0,0,0,1,0⟩,
    ⟨-21600,1,0,0,2,0,0,0,0,0,0,0,1,0⟩,
    ⟨-10368,2,1,0,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨5184,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
    ⟨3456,0,0,0,1,1,0,0,0,0,0,0,1,0⟩,
    ⟨7776,1,0,0,0,0,0,1,0,0,0,0,1,0⟩,
    ⟨12960,1,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
  rw [powerTerms,h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,powerValue,
    pow_zero,pow_one,mul_one,one_mul,add_zero,Int.cast_neg,Int.cast_ofNat]
  unfold detThree detSlope
  ring

#print axioms det_original_3

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Eliminate u without dividing by f or by A. This identity remains usable
on charts with either affine coordinate unbounded. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

section
variable {K : Type} [CommRing K]

def detX (A L : K) (z : Fin 11→K) :=
  2592*detBase A L z*(detThree A L z-3*z 8*detOne A L z)+
    1728*z 9*detOne A L z*detSlope A L z

theorem detX_zero (A L : K) (z : Fin 11→K) (h : ∀ j,liftRow A L z j=0) :
    detX A L z=0 := by
  have e0 := h 0
  have e1 := h 1
  have e3 := h 3
  rw [det_original_0] at e0
  rw [det_original_1] at e1
  rw [det_original_3] at e3
  unfold detX
  linear_combination 2592 * detBase A L z * e3 -
    2592 * z 4 * detSlope A L z * e0 +
    (1728 * z 9 * detSlope A L z - 7776 * z 8 * detBase A L z) * e1

theorem detX_map {F : Type} [CommRing F] (φ : K→+*F)
    (A L : K) (z : Fin 11→K) : φ (detX A L z)=detX (φ A) (φ L) (φ ∘ z) := by
  simp only [detX,detBase,detOne,detThree,detSlope,Function.comp_apply,
    map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]

theorem detX_bottom (L : K) (z : Fin 11→K)
    (hd : z 0=0) (hf : z 2=0) (hg : z 9=0) :
    detX 0 L z= -2786281390080*z 8^2*z 5*z 1^3 := by
  simp [detX,detBase,detOne,detThree,hd,hf,hg]
  ring

end

theorem no_detX {K : Type} [Field K] [CharP K 31] (L : K) (z : Fin 11→K)
    (hd : z 0=0) (hf : z 2=0) (hg : z 9=0) (hb : z 8≠0) (hs : z 5≠0)
    (h : detX 0 L z=0) : z 1=0 := by
  have n : (2786281390080:K)≠0 :=
    fun e=>(by decide : ¬(31:ℕ)∣2786281390080)
      ((CharP.cast_eq_zero_iff K 31 2786281390080).mp e)
  rw [detX_bottom L z hd hf hg] at h
  by_contra hx
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n)
    (pow_ne_zero _ hb)) hs) (pow_ne_zero _ hx) h

#print axioms detX
#print axioms detX_zero
#print axioms detX_map
#print axioms detX_bottom
#print axioms no_detX

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
