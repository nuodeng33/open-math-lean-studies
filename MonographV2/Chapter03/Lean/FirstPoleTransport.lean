import PrimeLocalField
import FirstPoleEmbeddings
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Valuation.ValuationRing

/-! An element is regular at the induced place if and only if its
image is regular at the fixed top place. The reverse implication uses
a denominator for the inverse in the middle valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Ideal Semilinear
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

variable {A L E : Type} [CommRing A] [Field L] [Field E]
  [Algebra A L] [Algebra A E]
local notation "B" => integralClosure A L
local notation "C" => integralClosure A E

def regular (q : Ideal B) [q.IsPrime] (x : L) : Prop := ∃ y, primeToField q y = x

theorem regular_iff (q : Ideal B) [q.IsPrime] (x : L) :
    regular q x ↔ ∃ a b : B, b ∉ q ∧ x * b.val = a.val := by
  let T := Localization.AtPrime q
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj q.primeCompl y
    change y * algebraMap B T b.val = algebraMap B T a at h
    have w := congrArg (primeToField q) h
    rw [map_mul,primeToField_map,primeToField_map] at w
    exact ⟨a,b.val,b.property,w⟩
  · rintro ⟨a,b,hb,h⟩
    refine ⟨IsLocalization.mk' T a (⟨b,hb⟩ : q.primeCompl),?_⟩
    have ne : b.val ≠ 0 := fun e => hb ((show b = 0 from Subtype.ext e) ▸ zero_mem q)
    apply mul_right_cancel₀ ne
    rw [h,←primeToField_map q b,←map_mul,IsLocalization.mk'_spec,primeToField_map]

theorem regular_map (q : Ideal B) [q.IsPrime] (P : Ideal C) [P.IsPrime]
    (f : B →+* C) (σ : L →+* E) (lift : ∀ a, (f a).val = σ a.val)
    (over : P.comap f = q) (x : L) (h : regular q x) : regular P (σ x) := by
  obtain ⟨a,b,hb,he⟩ := (regular_iff q x).mp h
  refine (regular_iff P _).mpr ⟨f a,f b,fun h => hb (over ▸
    (show b ∈ P.comap f from h)),?_⟩
  rw [lift,lift,←map_mul,he]

variable (K : Type) [Field K] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]

include K in
theorem pole_denominator (q : Ideal B) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] {x : L} (h : ¬regular q x) :
    ∃ a b : B, a ∈ q ∧ b ∉ q ∧ x * a.val = b.val := by
  let T := Localization.AtPrime q
  let := primeFieldAlg q
  have : IsFractionRing T L := primeFieldFraction (K:=K) q
  have hx : x ≠ 0 := fun e => h ⟨0,(map_zero _).trans e.symm⟩
  have ht : regular q x⁻¹ :=
    (ValuationRing.isInteger_or_isInteger T x).resolve_left h
  obtain ⟨a,b,hb,he⟩ := (regular_iff q _).mp ht
  have e : x * a.val = b.val := by rw [←he,mul_inv_cancel_left₀ hx]
  exact ⟨a,b,Classical.byContradiction fun ha => h ((regular_iff q x).mpr ⟨b,a,ha,e⟩),hb,e⟩

include K in
theorem regular_map_iff (q : Ideal B) [q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime q)] (P : Ideal C) [P.IsPrime]
    (f : B →+* C) (σ : L →+* E) (lift : ∀ a, (f a).val = σ a.val)
    (over : P.comap f = q) (x : L) : regular P (σ x) ↔ regular q x := by
  refine ⟨fun h => ?_, regular_map q P f σ lift over x⟩
  by_contra contra
  obtain ⟨a,b,ha,hb,he⟩ := pole_denominator K q contra
  obtain ⟨c,d,hd,hc⟩ := (regular_iff P _).mp h
  have ha' : f a ∈ P := show a ∈ P.comap f by rw [over];exact ha
  have hb' : f b ∉ P := show b ∉ P.comap f by rw [over];exact hb
  have eq : c * f a = f b * d := by
    apply Subtype.ext
    change c.val * (f a).val = (f b).val * d.val
    rw [←hc,lift,lift,mul_right_comm,←map_mul,he]
  have mem : f b * d ∈ P := eq ▸ P.mul_mem_left c ha'
  exact hd ((Ideal.IsPrime.mem_or_mem inferInstance mem).resolve_left hb')

#print axioms regular_iff
#print axioms regular_map
#print axioms pole_denominator
#print axioms regular_map_iff
end
end MultiplicationBudget.BReflection.GeometricMass
