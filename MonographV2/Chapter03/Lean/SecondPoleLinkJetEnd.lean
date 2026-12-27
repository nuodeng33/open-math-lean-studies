import SecondPoleLinkJetPrior
import SecondPoleLinkEscape

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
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


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


/-- Every odd-degree good prime at a constant pole is excluded by the
original pair of high and low rows, using the actual scales and labels. -/
theorem second_constant_no_odd (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B) : False := by
  let v := secondV q
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let ρ := IsLocalRing.residue I
  let F := C.bounds
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨p,y,u,x,d,hy,hu,hz⟩ := second_physical_jet_cases q hq ho A B C
  let z := biChartAssignment (ρ ∘ y) (ρ ∘ u) x d
  obtain ⟨pa,pb,za,zb⟩ := second_jet_priorities q A B p C y u hy hu x d
  let full := secondFiniteResidueConstants q ∘ vars 31
  have lift (a b : Bool) (ha : if a then A=trueParam else v trueParam<v A)
      (hb : if b then B=1 else 1<v B) :
      ∃ w : ℕ→E, AlgebraicIndependent ℚ (biScalarLabels w) ∧ secondChartMask a b w=z := by
    have hm := secondFinite_actual_masked_labels q A B hA0 hB0 F.param F.big a b ha hb y hy
    change ρ ∘ y=secondLabelMask a b full at hm
    refine ⟨secondChartLift a b full (ρ ∘ u) x d,?_,?_⟩
    · rw [secondChartLift_full_labels]
      exact secondFiniteResidueLabels_independent q
    rw [secondChartLift_mask_assignment,←hm]
  have leading (hl : v secondOriginalEvenRow.c⁻¹<v secondOriginalEvenRow.x) :
      (v trueParam<v A → v B=1 → z 0=0) ∧
      (v A=v trueParam → 1<v B → z 1=0) := by
    obtain ⟨hH,hJ⟩ := second_constant_x_larger q A B F C.lower hl
    have small (h : v trueParam<v A*v B) :
        v (actualSecondShiftedA*secondFiniteShiftedB)<v A*v B := by
      by_contra! h'
      rw [map_mul] at h'
      exact hH.not_ge (h'.trans_eq (second_shifted_top_norm q (h.trans_le h')).symm)
    constructor
    · intro ha hb
      have h := ha.trans_le (le_mul_of_one_le_right zero_le F.big)
      exact za ((second_constant_lead q hq A B F C.lower.hd (small h) h hJ).1 hb)
    intro ha hb
    have h := ha.symm.trans_lt (lt_mul_of_one_lt_right F.pos hb)
    exact zb ((second_constant_lead q hq A B F C.lower.hd (small h) h hJ).2 ha)
  rcases F.param.eq_or_lt with ha|ha
  · have hA := C.keepA ha.symm
    rcases F.big.eq_or_lt with hb|hb
    · obtain ⟨w,hAI,hw⟩ := lift true true hA (C.keepB hb.symm)
      have he : w=z := hw
      rw [he] at hAI
      exact hz.elim (jet_rank16 z hAI) (fun h => jet_rank13 z hAI h.2)
    obtain ⟨w,hAI,hw⟩ := lift true false hA hb
    have h₁ : w 1=z 1 := congrFun hw 1
    have h₃ : w 3=z 3 := congrFun hw 3
    apply jet_second_lost w hAI (by rw [h₁,h₃];exact pb hb)
    rw [hw,h₁]
    exact hz.imp id (fun ⟨hl,h⟩ => ⟨(leading hl).2 ha.symm hb,h⟩)
  rcases F.big.eq_or_lt with hb|hb
  · obtain ⟨w,hAI,hw⟩ := lift false true ha (C.keepB hb.symm)
    have h₀ : w 0=z 0 := congrFun hw 0
    have h₂ : w 2=z 2 := congrFun hw 2
    apply jet_one_lost w hAI (by rw [h₀,h₂];exact pa ha)
    rw [hw,h₀]
    exact hz.imp id (fun ⟨hl,h⟩ => ⟨(leading hl).1 ha hb.symm,h⟩)
  obtain ⟨w,hAI,hw⟩ := lift false false ha hb
  have h₀ : w 0=z 0 := congrFun hw 0
  have h₁ : w 1=z 1 := congrFun hw 1
  have h₂ : w 2=z 2 := congrFun hw 2
  have h₃ : w 3=z 3 := congrFun hw 3
  apply jet_neither w hAI (by rw [h₀,h₂];exact pa ha) (by rw [h₁,h₃];exact pb hb)
  rw [hw]
  exact hz.imp id And.right

/-- After the constant and quartic ranges the only possible odd poles
are a divergent high coefficient or a quadratic displacement. -/
def secondOuterPole (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  if v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1 then
    max 1 (v z.t)<v z.s ∧ secondShiftControl q
  else True

theorem second_outer_iff (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ secondOuterPole q := by
  rw [second_escape_iff q hq ho]
  unfold secondEscape secondOuterPole
  dsimp only
  split
  · split
    · next hs =>
        constructor
        · rintro ⟨_,_,A,B,C,_⟩
          exact (second_constant_no_odd q hq ho A B C).elim
        exact fun h => (h.1.not_ge hs).elim
    next hs => exact (and_iff_right (lt_of_not_ge hs)).symm
  exact Iff.rfl

def secondOuterSet (ι : Fintype SecondActualPrime) : Finset SecondActualPrime := by
  classical
  letI := ι
  exact Finset.univ.filter fun q : SecondActualPrime =>
    secondGood q ∧ Odd (secondInertia q) ∧ secondOuterPole q

theorem I₂_mod_outer (ι : Fintype SecondActualPrime) :
    I₂ ι % 2=(secondOuterSet ι).card % 2 := by
  classical
  let _ := ι
  rw [I₂_mod_count]
  have he : secondOddPoles ι=secondOuterSet ι := by
    ext q
    rw [mem_secondOddPoles,secondOuterSet,Finset.mem_filter,and_iff_right (Finset.mem_univ q)]
    constructor
    · rintro ⟨⟨hq,h⟩,ho⟩
      exact ⟨hq,ho,(second_outer_iff q hq ho).mp h⟩
    rintro ⟨hq,ho,h⟩
    exact ⟨⟨hq,(second_outer_iff q hq ho).mpr h⟩,ho⟩
  rw [he]

#print axioms second_constant_no_odd
#print axioms secondOuterPole
#print axioms second_outer_iff
#print axioms secondOuterSet
#print axioms I₂_mod_outer

end
end MultiplicationBudget.BReflection.Semilinear

