import FirstPoleRetained
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyOne familyOne_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyOne familyOne_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyOne familyOne_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyOne familyOne_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource

abbrev FirstOriginalIntegral := integralClosure PencilBase PencilSource
local notation "C₁" => FirstOriginalIntegral
local instance : IsDedekindDomain C₁ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₁
local instance : IsFractionRing C₁ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource

theorem actualFirst_ne_bot (q : FirstPlaces) : q.val ≠ ⊥ := by
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  have hi : Function.Injective (algebraMap PencilBase C₁) := by
    intro a b he
    exact baseEmbedding_injective familyOne familyOne_injective (congrArg Subtype.val he)
  let : FaithfulSMul PencilBase C₁ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  exact Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot (L 31)) q.property

def actualFirstHeightOne (q : FirstPlaces) : HeightOneSpectrum C₁ :=
  ⟨q.val,q.property.1,actualFirst_ne_bot q⟩

theorem firstAdic_base_le_one (q : FirstPlaces) (a : PencilBase) :
    (actualFirstHeightOne q).valuation PencilSource (baseEmbedding familyOne familyOne_injective a) ≤ 1 :=
  (actualFirstHeightOne q).valuation_le_one (algebraMap PencilBase C₁ a)

theorem firstAdic_constant_unit (q : FirstPlaces) {a : L 31} (ha : a ≠ 0) :
    (actualFirstHeightOne q).valuation PencilSource
      (baseEmbedding familyOne familyOne_injective (C a)) = 1 := by
  let : q.val.IsPrime := q.property.1
  let V := actualFirstHeightOne q
  let d := algebraMap PencilBase C₁ (C a)
  change V.valuation PencilSource (algebraMap C₁ PencilSource d) = 1
  apply V.valuation_eq_one_iff_notMem.mpr
  intro hd
  have hu : IsUnit d := ((isUnit_iff_ne_zero.mpr ha).map C).map (algebraMap PencilBase C₁)
  exact V.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)

theorem firstAdic_trueLabels_unit (q : FirstPlaces) (j : Fin 31) :
    (actualFirstHeightOne q).valuation PencilSource (trueLabels familyOne familyOne_injective j) = 1 := by
  apply firstAdic_constant_unit q
  intro h
  exact MvPolynomial.X_ne_zero j ((IsFractionRing.injective P31 (L 31)) (h.trans (map_zero _).symm))

theorem firstAdic_nat_unit (q : FirstPlaces) (n : ℕ) (hn : n ≠ 0) :
    (actualFirstHeightOne q).valuation PencilSource (n : PencilSource) = 1 := by
  have h := firstAdic_constant_unit q (a:=(n:L 31)) (Nat.cast_ne_zero.mpr hn)
  rw [map_natCast,map_natCast] at h
  exact h

theorem firstAdic_trueParam_small (q : FirstPlaces) :
    (actualFirstHeightOne q).valuation PencilSource trueParam < 1 := by
  let : q.val.LiesOver (zeroPrime (L 31)) := q.property.2
  let d := algebraMap PencilBase C₁ X
  have hd : d ∈ q.val := by
    change X ∈ q.val.comap (algebraMap PencilBase C₁)
    rw [←Ideal.under,←q.val.over_def (zeroPrime (L 31))]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht : algebraMap C₁ PencilSource d=trueParam := baseEmbedding_X familyOne familyOne_injective
  rw [←ht]
  exact ((actualFirstHeightOne q).valuation_lt_one_iff_mem _).mpr hd

def firstOriginalTargetLabels := scale dst₁ trueParam (trueLabels familyOne familyOne_injective)

theorem firstAdic_target_exact (q : FirstPlaces) (j : Fin 31) :
    (actualFirstHeightOne q).valuation PencilSource (firstOriginalTargetLabels j) =
      ((actualFirstHeightOne q).valuation PencilSource trueParam)^(dst₁ j%2) := by
  rw [firstOriginalTargetLabels,scale,map_mul,firstAdic_trueLabels_unit,one_mul,map_pow]


private theorem odd_cross {C F : Type} [CommRing C] [Field F]
    (i : C →+* F) (hi : Function.Injective i)
    (g : C ≃+* C) (σ : F ≃+* F) (hg : ∀ a, i (g a) = σ (i a))
    (n b : C) (x : F) (h : x * i b = i n) (hs : σ x = -x) :
    g n * b + n * g b = 0 := by
  apply hi
  rw [map_add,map_mul,map_mul,hg,hg,←h,map_mul,hs,map_zero]
  ring

private theorem cross_mem {R : Type} [CommRing R] (p : Ideal R) (g : R ≃+* R)
    (hres : ∀ a, g a-a ∈ p) (n b : R) (hcross : g n*b+n*g b=0) :
    (2:R)*n*b ∈ p := by
  have he : (2:R)*n*b = -((g n-n)*b+n*(g b-b)) := by linear_combination hcross
  rw [he,Ideal.neg_mem_iff]
  exact p.add_mem (p.mul_mem_right b (hres n)) (p.mul_mem_left n (hres b))

theorem first_integral_odd_small (q : FirstPlaces)
    (hq : actualGood familyOne familyOne_special (family₁_sign_fixed _) q)
    (x : PencilSource) (hs : fractionSign P31 x= -x)
    (hx : (actualFirstHeightOne q).valuation PencilSource x ≤ 1) :
    (actualFirstHeightOne q).valuation PencilSource x < 1 := by
  let α:=polynomialSign (L 31)
  let σ:=fractionSign P31
  let hc : CommutesBase α σ := actual_base_commutes familyOne familyOne_injective (family₁_sign_fixed _)
  let g:=restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg:=restrict_commutes α σ hc (fractionSign_involutive P31)
  let p:=zeroPrime (L 31)
  let hp:=polynomialSign_baseResidueFixed (L 31)
  let : q.val.IsPrime := q.property.1
  let : q.val.LiesOver p := q.property.2
  change ∃ hfix:primeAction α g hg p hp q=q,fixedResidueAuto α g hg p hp q hfix=1 at hq
  obtain ⟨hfix,H⟩:=hq
  have hres (a : C₁) : g a-a ∈ q.val := by
    have he := DFunLike.congr_fun H (Ideal.Quotient.mk q.val a)
    change Ideal.Quotient.mk q.val (g a)=Ideal.Quotient.mk q.val a at he
    exact Ideal.Quotient.eq.mp he
  let v := actualFirstHeightOne q
  let ι := algebraMap C₁ PencilSource
  have hgι (a : C₁) : ι (g a)=σ (ι a) := rfl
  obtain ⟨n,d,hn⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  let b : C₁ := d.val
  change x*ι b=ι n at hn
  have hb : b ∉ q.val := d.property
  have hcross : g n*b+n*g b=0 :=
    odd_cross ι (IsFractionRing.injective C₁ PencilSource) g σ hgι n b x hn hs
  have hmem : (2:C₁)*n*b ∈ q.val := cross_mem q.val g hres n b hcross
  have h₂ : (2:C₁) ∉ q.val := by
    have he : v.valuation PencilSource (ι 2)=1 := by
      rw [map_ofNat]
      exact firstAdic_nat_unit q 2 (by decide)
    exact v.valuation_eq_one_iff_notMem.mp he
  have hn' : n ∈ q.val :=
    (q.property.1.mem_or_mem ((q.property.1.mem_or_mem hmem).resolve_right hb)).resolve_left h₂
  have hsmall : v.valuation PencilSource (ι n) < 1 := (v.valuation_lt_one_iff_mem _).mpr hn'
  have hunit : v.valuation PencilSource (ι b)=1 := v.valuation_eq_one_iff_notMem.mpr hb
  rw [←hn,map_mul,hunit,mul_one] at hsmall
  exact hsmall

abbrev originalVal (q : FirstPlaces) := (actualFirstHeightOne q).valuation PencilSource

theorem original_regular (q : FirstPlaces) (x : PencilSource) :
    originalVal q x ≤ 1 ↔ regular q.val x := by
  let v := actualFirstHeightOne q
  rw [regular_iff]
  constructor
  · intro hx
    obtain ⟨n,d,hn⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    exact ⟨n,d.val,d.property,hn⟩
  · rintro ⟨a,b,hb,he⟩
    have hu : originalVal q b.val = 1 := v.valuation_eq_one_iff_notMem.mpr hb
    have ha : originalVal q a.val ≤ 1 := v.valuation_le_one a
    rw [←he,map_mul,hu,mul_one] at ha
    exact ha

theorem original_small (q : FirstPlaces) (x : PencilSource) :
    originalVal q x < 1 ↔ inMaximal PencilSource (zeroPrime (L 31)) q x := by
  by_cases he : x = 0
  · simp [inMaximal,he]
  have hn := (originalVal q).ne_zero_iff.mpr he
  rw [inMaximal,or_iff_right he,←original_regular,map_inv₀,not_le]
  exact (one_lt_inv₀ (pos_of_ne_zero hn)).symm

theorem original_away (q : FirstPlaces) :
    awayPacket q ↔ (∃ j, 1 < originalVal q (physical src₁ j)) ∧
      ¬entryTest (fun z => originalVal q z < 1) sourceLabel sourceRows := by
  have small : (fun z => originalVal q z < 1) =
      inMaximal PencilSource (zeroPrime (L 31)) q := by
    funext z
    exact propext (original_small q z)
  unfold awayPacket packetAt
  dsimp only
  rw [small]
  refine and_congr ?_ Iff.rfl
  simp only [←original_regular, not_forall, not_le]

theorem first_odd_ne_unit {q : FirstPlaces} (hq : retainedAway q) (x : PencilSource)
    (hx : fractionSign P31 x = -x) : originalVal q x ≠ 1 := by
  intro h
  exact ne_of_lt (first_integral_odd_small q hq.1 x hx h.le) h

#print axioms firstAdic_target_exact
#print axioms firstAdic_trueParam_small
#print axioms first_integral_odd_small
#print axioms original_regular
#print axioms original_small
#print axioms original_away
#print axioms first_odd_ne_unit
end
end MultiplicationBudget.BReflection.GeometricMass
