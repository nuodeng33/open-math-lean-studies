import FirstPoleLaw
import FirstPoleDegree
import SecondPoleLinkMass

/-! Counting odd residue fields over both original pencils. The geometric
packet has already been separated, with no parity hypothesis on a
single branch in that packet. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 23500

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


abbrev firstInertia (q : FirstPlaces) : ℕ :=
  Ideal.inertiaDeg (S:=C₁) q.val PencilBase

abbrev firstRamification (q : FirstPlaces) : ℕ :=
  Ideal.ramificationIdx (S:=C₁) q.val PencilBase

#print axioms firstInertia
#print axioms firstRamification

abbrev firstGood (q : FirstPlaces) :=
  actualGood familyOne familyOne_special (family₁_sign_fixed _) q

private theorem first_quotient_neg :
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
theorem first_good_ramification_odd (q : FirstPlaces) (hq : firstGood q) :
    Odd (firstRamification q) := by
  have hi : Function.Injective (algebraMap PencilBase C₁) := by
    intro a b h
    exact baseEmbedding_injective familyOne familyOne_injective (congrArg Subtype.val h)
  let _ : FaithfulSMul PencilBase C₁ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let α := polynomialSign (L 31)
  let σ := fractionSign P31
  let hc : CommutesBase α σ :=
    actual_base_commutes familyOne familyOne_injective (family₁_sign_fixed _)
  let g := restrictInvolution α σ hc (fractionSign_involutive P31)
  let hg := restrict_commutes α σ hc (fractionSign_involutive P31)
  let p := zeroPrime (L 31)
  let hp := polynomialSign_baseResidueFixed (L 31)
  change ∃ hfix : primeAction α g hg p hp q = q, fixedResidueAuto α g hg p hp q hfix = 1 at hq
  obtain ⟨hfix,hres⟩ := hq
  exact fixed_ramification_odd α g hg (restrict_involutive α σ hc (fractionSign_involutive P31))
    p hp X X_ne_zero rfl (polynomialSign_X _) first_quotient_neg q hfix hres

def firstPoles (ι : Fintype FirstPlaces) : Finset FirstPlaces :=
  letI := ι
  letI : DecidablePred retainedAway := Classical.decPred _
  Finset.univ.filter retainedAway

@[simp] theorem mem_firstPoles (ι : Fintype FirstPlaces) (q : FirstPlaces) :
    q ∈ firstPoles ι ↔ retainedAway q := by
  let _ := ι
  let _ : DecidablePred retainedAway := Classical.decPred _
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q))

/-- Keep only the places with odd residue degree. The second pencil does
not enter this definition or the following count. -/
def firstOddPoles (ι : Fintype FirstPlaces) : Finset FirstPlaces :=
  (firstPoles ι).filter fun q => firstInertia q % 2 = 1

theorem mem_firstOddPoles (ι : Fintype FirstPlaces) (q : FirstPlaces) :
    q ∈ firstOddPoles ι ↔ retainedAway q ∧ Odd (firstInertia q) := by
  unfold firstOddPoles
  rw [Finset.mem_filter,mem_firstPoles,←Nat.not_even_iff_odd,Nat.even_iff]
  exact and_congr_right fun _ => by omega

theorem retained_mod_count (ι : Fintype FirstPlaces) :
    firstWeight retainedAway ι % 2 = (firstOddPoles ι).card % 2 := by
  change (∑ q ∈ firstPoles ι, firstRamification q * firstInertia q) % 2 = _
  exact SecondPole.weighted_parity_count (firstPoles ι)
    (fun q => firstRamification q) (fun q => firstInertia q)
    (fun q hq => first_good_ramification_odd q ((mem_firstPoles ι q).mp hq).1)


variable {Ω Γ : Type} [Field Ω] [CharZero Ω] [Algebra PencilField Ω] [IsAlgClosed Ω]
  [LinearOrderedCommGroupWithZero Γ] {ν : Valuation Ω Γ}

theorem odd_places_formula (hc : CenteredAtZero ν)
    (i : Fintype FirstPlaces) (j : Fintype SecondPlaces) :
    OrderedB.N % 2 = (Nat.card (NormalizedPacket ν) +
       (firstOddPoles i).card + (secondOddPoles j).card) % 2 := by
  have := adjusted_degree hc i j
  have := retained_mod_count i
  have := I₂_mod_count j
  omega

theorem after_twelve (hc : CenteredAtZero ν) (hn : Nat.card (NormalizedPacket ν)=36)
    (i : Fintype FirstPlaces) (j : Fintype SecondPlaces) :
    Nat.card (PacketSolutions ν)=12 ∧
      (Even OrderedB.N ↔ (firstOddPoles i).card%2 = (secondOddPoles j).card%2) := by
  refine ⟨(packet_twelve_iff ν).mpr hn,?_⟩
  have h := odd_places_formula hc i j
  rw [Nat.even_iff]
  omega

theorem odd_place_chart (hc : CenteredAtZero ν)
    (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    retainedAway q ∧ Odd (firstRamification q) ∧ Odd (firstInertia q) ∧
    ∃ σ : FirstEmb Ω, supports ν q σ ∧ escapes ν (original Ω σ) ∧
      ¬packet ν (original Ω σ) ∧ Alternatives ν (original Ω σ).val := by
  obtain ⟨h,hf⟩ := (mem_firstOddPoles i q).mp hq
  have he := first_good_ramification_odd q h.1
  have hw : Odd (weightOf q) := he.mul hf
  exact ⟨h,he,hf,first_prime_chart hc i q h (by obtain ⟨k,hk⟩ := hw; omega)⟩

#print axioms first_good_ramification_odd
#print axioms mem_firstOddPoles
#print axioms retained_mod_count
#print axioms odd_places_formula
#print axioms after_twelve
#print axioms odd_place_chart
end
end MultiplicationBudget.BReflection.GeometricMass
