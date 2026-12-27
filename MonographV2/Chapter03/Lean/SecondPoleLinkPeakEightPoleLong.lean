import SecondPoleLinkPeakEightPoleMiddle
import SecondPoleLinkPeakEightBounded
import SecondPoleLinkPeakEightAffine

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightShallow1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightShallow2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightShallow3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightShallow4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightShallow5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightShallow6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightShallow7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightShallow8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightShallow9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q
local notation "μ" => secondOriginalEvenRow.d⁻¹
open SecondPole.Sector

theorem OcticFrame.Valid.small_conflict (h : d.Valid μ σ)
    (ho : Odd (secondInertia q)) (b C : secondDVR q)
    (w : OcticWeights.Valid (q:=q) ⟨1,b,1,C,1⟩ μ σ) (hz : ρ b=0) : False := by
  have eq : PoleSystem (Sector.Point.map ρ (d.point 1 C 1)) 1 0 1 := by
    simpa only [map_one,hz] using w.observed h
  rcases h.orient ho with ⟨p,q0,ax,_,_,_,_,early⟩|⟨p,ax,_,_,_,_,early⟩
  · have y := eq.original p q0 (map_one _)
    simp only [Sector.Point.map,OcticFrame.point,map_one] at y
    exact y.small_chart ax early
  have y := eq.exchange p (map_one _)
  simp only [Sector.Point.map,OcticFrame.point,map_one] at y
  exact y.small_chart ax early

/-- If the quartic is a pole, the constant exceeds the product of
the quartic and the eighth coefficient in absolute value. -/
theorem second_octic_shallow (hq : secondGood q) (ho : Odd (secondInertia q))
    (p : secondEightBand q) (ht : ν (Z).d^2<ν (Z).t) :
    ν (Z).d*ν (Z).t<ν (Z).c := by
  have dp := zero_lt_one.trans p.1.1
  have tp := (pow_pos dp 2).trans ht
  have dn := (ν).pos_iff.mp dp
  have tn := (ν).pos_iff.mp tp
  have vb : ν ((Z).d^2/(Z).t)<1 := by rw [map_div₀,map_pow,div_lt_one₀ tp];exact ht
  have hv : ∀ y, (∃ a, ι a=y) ↔ ν y≤1 := second_scalar_local_iff q
  obtain ⟨b,eb⟩ := (hv _).mpr vb.le
  have h0 : ρ b=0 := strict_zero ν ι (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) _ (by rwa [eb])
  obtain ⟨f,k⟩ := (OcticScale.shallow p.1 ht (p.2.2 ht).1).select hq
  by_contra! hc
  have vc : ν ((Z).c/((Z).d*(Z).t))≤1 := by
    rw [map_div₀,map_mul,div_le_one₀ (mul_pos dp tp)]
    exact hc
  obtain ⟨C,ec⟩ := (hv _).mpr vc
  apply k.small_conflict ho b C _ h0
  constructor
  · change ι 1≠0;rw [map_one];exact one_ne_zero
  · change ι b≠0;rw [eb];exact div_ne_zero (pow_ne_zero _ dn) tn
  · change ι 1≠0;rw [map_one];exact one_ne_zero
  · change μ^2*(ι 1*ι b*(Z).t)=1
    rw [map_one,eb]
    field_simp
  · change μ^3*(ι 1*(ι 1)^2*ι b*(Z).c)=ι C
    rw [map_one,eb,ec]
    field_simp
  · change μ*(Z).d=ι 1
    rw [map_one,inv_mul_cancel₀ dn]
  change μ*ι b=(Z).d/(Z).t
  rw [eb]
  field_simp

#print axioms OcticFrame.Valid.small_conflict
#print axioms second_octic_shallow

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

def UnitHigh (a b f g n : K) : Prop :=
  g=0 ∨ ∃ u : K, -40*b+(u+2)*g=0 ∧
    600*a*b-120*a*b*u+(a*g+b*f)*(3*u-34)+2*f*g+(-u+5/3)*n=0

theorem unit_high {u v : K} (active : u≠0 ∨ v≠0)
    (h : v*(6*g-120*b)+u*(3*g)=0)
    (k : v*(14400*a*b+40*n+48*f*g-816*a*g-816*b*f)+u*(-24*(120*a*b+n)+72*(a*g+b*f))=0) :
    UnitHigh a b f g n := by
  by_cases zg : g=0
  · exact Or.inl zg
  have zv : v≠0 := by
    intro e
    rw [e,zero_mul,zero_add] at h
    exact (mul_ne_zero (active.resolve_right (not_not.mpr e)) (mul_ne_zero (by norm_num) zg)) h
  refine Or.inr ⟨u/v,?_,?_⟩
  · linear_combination (norm := (field_simp;ring)) h/(3*v)
  linear_combination (norm := (field_simp;ring)) k/(24*v)

theorem Initial.unit_high {w : Point K} {u v : K} (h : Initial w 0 u v)
    (hd : w.d=1) (η : w.e=0) (p : w.P=0) (q : w.Q=0) (l : w.L=0) (active : u≠0 ∨ v≠0) :
    UnitHigh w.a w.b w.f w.g w.n ∧ UnitHigh w.b w.a w.g w.f w.n := by
  have ha := h.a
  have hb := h.b
  have hm := h.m
  simp [valueA0,valueB0,valueM0,hd,η,p,q,l] at ha hb hm
  constructor
  · apply Sector.unit_high active
    · linear_combination hb
    linear_combination hm
  apply Sector.unit_high active
  · linear_combination ha
  linear_combination hm

theorem PoleSystem.unit_zero
    (h : PoleSystem (oriented a f s b g r n η P Q c 1) 0 1 1) (hc : c≠0) : η=0 := by
  have u := h.r4
  rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at u
  simp only [projected4,oriented] at u
  apply mul_right_cancel₀ hc
  linear_combination -u/9

#print axioms UnitHigh
#print axioms unit_high
#print axioms Initial.unit_high
#print axioms PoleSystem.unit_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightPoleLimit1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleLimit2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleLimit3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightPoleLimit4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightPoleLimit5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightPoleLimit6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightPoleLimit7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightPoleLimit8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightPoleLimit9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q
local notation "μ" => secondOriginalEvenRow.d⁻¹
open SecondPole.Sector


theorem OcticFrame.Valid.unit_extra (h : d.Valid μ μ)
    (p : d.odd 3=0) (l : d.odd 4=0) (s : d.even 3=0)
    (H : ρ d.topH≠0) (η : d.odd 6=0) :
    UnitHigh (d.even 0) (d.odd 0) (d.even 1) (d.odd 1) (d.odd 5) ∧
    UnitHigh (d.odd 0) (d.even 0) (d.odd 1) (d.even 1) (d.odd 5) := by
  rcases h.unit_head with ⟨_,z,_⟩|⟨X,hX,e,_⟩
  · exact (H z).elim
  have x0 := (mul_eq_zero.mp (e.symm.trans η)).resolve_right H
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ y, (∃ a, ι a=y) ↔ ν y≤1 := second_scalar_local_iff q
  obtain ⟨U,V,b,j⟩ := projective ν ι hi hv (μ^2*(Z).u)
  have v : ρ U≠0 ∨ ρ V≠0 := by
    rcases j with z|⟨z,_⟩
    · exact Or.inr (by rw [z,map_one];exact one_ne_zero)
    exact Or.inl (by rw [z,map_one];exact one_ne_zero)
  have a : ι 0=μ^2*0 := by rw [map_zero,mul_zero]
  have c : ι 0=μ^3*0 := by rw [map_zero,mul_zero]
  have k := h.initial (inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1) 0 0 X U V a c hX b
  dsimp only at k
  rw [x0] at k
  exact k.unit_high (map_one _) η p l s v

theorem OcticFrame.Valid.unit_conflict (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (p C : secondDVR q)
    (w : OcticWeights.Valid (q:=q) ⟨p,1,1,C,1⟩ μ μ)
    (hz : ρ p=0) (hc : ρ C≠0) : False := by
  have eq : PoleSystem (Sector.Point.map ρ (d.point 1 C 1)) 0 1 1 := by
    simpa only [map_one,hz] using w.observed h
  rcases h.orient ho with ⟨p0,q0,ax,k,_,_,_,early⟩|⟨l,ax,k,_,_,_,early⟩
  · have y := eq.original p0 q0 (map_one _)
    simp only [Sector.Point.map,OcticFrame.point,map_one] at y
    apply y.unit_chart ax early hc
    intro H _ z
    exact (h.unit_extra p0 q0 z (by rw [k];exact H) (y.unit_zero hc)).1
  have y := eq.exchange l (map_one _)
  simp only [Sector.Point.map,OcticFrame.point,map_one] at y
  apply y.unit_chart ax early hc
  intro H p0 q0
  exact (h.unit_extra p0 q0 l (by rw [k];exact H) (y.unit_zero hc)).2

#print axioms OcticFrame.Valid.unit_extra
#print axioms OcticFrame.Valid.unit_conflict

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightPoleLong1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleLong2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleLong3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightPoleLong4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightPoleLong5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightPoleLong6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightPoleLong7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightPoleLong8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightPoleLong9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q
local notation "μ" => secondOriginalEvenRow.d⁻¹
open SecondPole.Sector


theorem second_octic_tall_s (p : secondEightBand q) (ht : ν (Z).d^2<ν (Z).t)
    (hc : ν (Z).t^2≤ν (Z).d*ν (Z).c) : ν (Z).s^2<ν (Z).d^5 := by
  have dp := zero_lt_one.trans p.1.1
  have tp := (pow_pos dp 2).trans ht
  apply (mul_lt_mul_iff_left₀ (pow_pos tp 4)).mp
  calc
    _ ≤ ν (Z).s^2*(ν (Z).d*ν (Z).c)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hc 2) zero_le
    _ = ν (Z).d^2*(ν (Z).c^2*ν (Z).s^2) := by rw [mul_pow];ac_rfl
    _ < ν (Z).d^2*(ν (Z).d^3*ν (Z).t^4) :=
      mul_lt_mul_of_pos_left (p.2.2 ht).2 (pow_pos dp _)
    _ = _ := by rw [←mul_assoc,←pow_add]

theorem second_octic_tall (hq : secondGood q) (ho : Odd (secondInertia q))
    (k : secondEightBand q) (ht : ν (Z).d^2<ν (Z).t) (hc : ν (Z).t^2≤ν (Z).d*ν (Z).c) :
    ν (Z).t^2<ν (Z).d*ν (Z).c ∧
      ∃ d : OcticFrame q, d.Valid μ μ ∧
        PoleSystem (Sector.Point.map ρ (d.point 1 1 1)) 0 1 0 := by
  have dp := zero_lt_one.trans k.1.1
  have tp := (pow_pos dp 2).trans ht
  have dn := (ν).pos_iff.mp dp
  have tn := (ν).pos_iff.mp tp
  have v : ν ((Z).d^2/(Z).t)<1 := by rw [map_div₀,map_pow,div_lt_one₀ tp];exact ht
  have hv : ∀ y, (∃ a, ι a=y) ↔ ν y≤1 := second_scalar_local_iff q
  obtain ⟨p,ep⟩ := (hv _).mpr v.le
  have np : ι p≠0 := ep.symm ▸ div_ne_zero (pow_ne_zero _ dn) tn
  have zp : ρ p=0 := strict_zero ν ι (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) _ (by rwa [ep])
  obtain ⟨f,h⟩ := (OcticScale.finite k.1 (second_octic_tall_s k ht hc)).select hq
  have one : ι 1≠0 := by rw [map_one];exact one_ne_zero
  have ok (C e : secondDVR q) (ne : ι e≠0) (u : ι C=ι e*((Z).d*(Z).c/(Z).t^2)) :
      OcticWeights.Valid (q:=q) ⟨p,1,e,C,1⟩ μ μ := by
    refine ⟨np,one,ne,?_,?_,?_,?_⟩
    · change μ^2*(ι p*ι 1*(Z).t)=1
      rw [map_one,ep]
      field_simp
    · change μ^3*(ι e*(ι p)^2*ι 1*(Z).c)=ι C
      rw [map_one,ep,u]
      field_simp
    · change μ*(Z).d=ι 1
      rw [map_one,inv_mul_cancel₀ dn]
    change μ*ι 1=μ
    rw [map_one,mul_one]
  have high : ν (Z).t^2<ν (Z).d*ν (Z).c := by
    apply lt_of_le_of_ne hc
    intro eq
    have y : ν ((Z).d*(Z).c/(Z).t^2)=1 := by
      rw [map_div₀,map_mul,map_pow,←eq,div_self (pow_pos tp _).ne']
    obtain ⟨C,z⟩ := (hv _).mpr y.le
    have e : ρ C≠0 := (residue_unit ν ι (primeToField_injective (secondIdeal q))
      (second_scalar_local_iff q) C).mpr (by rwa [z])
    exact h.unit_conflict ho p C (ok _ _ one (by rw [map_one,one_mul,z])) zp e
  have j : 1<ν ((Z).d*(Z).c/(Z).t^2) := by
    rw [map_div₀,map_mul,map_pow,one_lt_div₀ (pow_pos tp _)]
    exact high
  have u := (ν).pos_iff.mp (zero_lt_one.trans j)
  have a : ν (((Z).d*(Z).c/(Z).t^2)⁻¹)<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ j
  obtain ⟨e,vv⟩ := (hv _).mpr a.le
  have je : ρ e=0 := strict_zero ν ι (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) _ (by rwa [vv])
  have lim := (ok 1 e (by rw [vv];exact inv_ne_zero u)
    (by rw [map_one,vv,inv_mul_cancel₀ u])).observed h
  exact ⟨high,f,h,by simpa only [zp,je,map_one] using lim⟩

#print axioms second_octic_tall_s
#print axioms second_octic_tall

end
end MultiplicationBudget.BReflection.Semilinear
