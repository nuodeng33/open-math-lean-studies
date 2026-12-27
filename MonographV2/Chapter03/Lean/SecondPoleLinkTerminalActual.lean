import SecondPoleLinkTerminalBounds
import SecondPoleLinkCenterProof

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

open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole

/-- The pure intercept alone, if zero in the physical residue, already
has the independent low label as its constant coefficient. -/
theorem second_pure_root_even (q : SecondActualPrime) (swap : Bool) (d : secondK q)
    (hr : Terminal.V (secondY q) swap d=0) : Even (secondInertia q) := by
  obtain ⟨hy,hdeg⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ (secondY q) at hy
  change secondInertia q = Module.finrank ↥(generated (secondY q)) (secondK q) at hdeg
  rw [hdeg]
  obtain ⟨A,_,C₀,D,hA,hq,_,hv,hd⟩ := coefficients_over_labels hy swap
  refine terminal_quadratic_even hy (lowSlot swap) A (-D) (-C₀) 1 hA one_ne_zero d ?_
  let φ := (generated (away (secondY q) (lowSlot swap))).val
  change secondY q (lowSlot swap)*φ 1=φ A*d^2+φ (-D)*d+φ (-C₀)
  rw [map_one,mul_one,map_neg,map_neg]
  change secondY q (lowSlot swap)=(A:secondK q)*d^2+ -(D:secondK q)*d+ -(C₀:secondK q)
  rw [hq,hv,hd]
  unfold Terminal.V at hr
  linear_combination hr

/-- The two normalized shifted leading coefficients both vanish at
the center. This strengthens the earlier non-strict estimate by one
valuation step independently of the orientation. -/
theorem second_terminal_high (q : SecondActualPrime)
    (ha : secondV q secondOriginalEvenRow.a≤1) (hd : secondV q secondOriginalEvenRow.d≤1)
    (d : SecondMiddle q) (he : d.Normalized q) (hc : d.AtCenter q) :
    let V := secondV q
    V secondFiniteActualH.snd=V d.A*V d.B ∧
    V d.μ*V (3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g)
      < V d.A*V d.B ∧
    V d.μ*V secondFiniteActualH1.snd < V d.A*V d.B := by
  let V := secondV q
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨_,hm,hA,hB,_,_,hx,hy,_,hAB,hμz,hμB,_⟩ := he
  obtain ⟨_,_,_,_,_,ha₀,hb₀,_,hnz,_⟩ := hc
  have ha' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA)
  have hb' := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB)
  have hrat : V (algebraMap ℚ PencilSource (3/8)) ≤ 1 := by
    rw [←map_algebra_rat (baseEmbedding familyTwo familyTwo_injective) (3/8)]
    exact secondAdic_base_le_one q _
  have h30 : V (secondOriginalTargetLabels 30)=V trueParam := by
    rw [secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29 : V (secondOriginalTargetLabels 29)=1 := by
    rw [secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]
  have hraw (u : secondDVR q) (a b M t : PencilSource)
      (hu : ρ u=0) (hp : 0<V M) (hs : i u=(a-b)/M) (h : V b≤V t) :
      V a<V M ∨ V a≤V t := by
    have hh := lt_of_le_of_ne ((hv _).mp ⟨u,rfl⟩)
      (fun k => (residue_unit V i hi hv u).mpr k hu)
    rw [hs,map_div₀,div_lt_one₀ hp] at hh
    rcases le_total (V b) (V (a-b)) with h'|h'
    · have h₀ := V.map_add_lt hh (h'.trans_lt hh)
      rw [sub_add_cancel] at h₀
      exact Or.inl h₀
    have h₀ := V.map_add_le (h'.trans h) h
    rw [sub_add_cancel] at h₀
    exact Or.inr h₀
  have h₁ := hraw (d.w 0) secondOriginalEvenRow.a
    (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 30) d.A trueParam
    ha₀ ha' (hx 0) (by rw [map_mul,h30];exact mul_le_of_le_one_left zero_le hrat)
  have h₂ := hraw (d.y 0) secondOriginalOddRow.b
    (algebraMap ℚ PencilSource (3/8)*secondOriginalTargetLabels 29) d.B 1
    hb₀ hb' (hy 0) (by rw [map_mul,h29,map_one,mul_one];exact hrat)
  rw [map_one] at h₂
  have hz' : trueParam≠0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  have hz := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hz')
  have hprod := terminal_product _ _ _ _ _ _ hm hAB hμz hμB ha' hb' hz h₁ h₂
  obtain ⟨hu,hv'⟩ := second_no_fg_bound q ha hd
  refine ⟨?_,(mul_le_mul_of_nonneg_left hu zero_le).trans_lt hprod,
    (mul_le_mul_of_nonneg_left hv' zero_le).trans_lt hprod⟩
  let H := 120*d.w 0*d.y 0+d.y 4
  have hH : ρ H≠0 := by
    unfold H
    rw [map_add,map_mul,map_mul,map_ofNat,ha₀,mul_zero,zero_mul,zero_add]
    exact hnz
  have hH' : i H=secondFiniteActualH.snd/(d.A*d.B) := by
    have hx₀ : i (d.w 0)=actualSecondShiftedA/d.A := hx 0
    have hy₀ : i (d.y 0)=secondFiniteShiftedB/d.B := hy 0
    have hn₀ : i (d.y 4)=trueParam*secondN/d.A/d.B := hy 4
    unfold H
    rw [map_add,map_mul,map_mul,map_ofNat,hx₀,hy₀,hn₀,second_normal_top]
    field_simp
  have hV := (residue_unit V i hi hv H).mp hH
  rwa [hH',map_div₀,map_mul V d.A d.B,div_eq_one_iff_eq (mul_pos ha' hb').ne'] at hV

#print axioms second_pure_root_even
#print axioms second_terminal_high

end
end MultiplicationBudget.BReflection.Semilinear

