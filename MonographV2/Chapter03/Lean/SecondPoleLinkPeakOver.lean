import SecondPoleLinkPeakLinear
import SecondPoleLinkPeakShape
import SecondPoleLinkLowProjection
import Mathlib.RingTheory.Valuation.LocalSubring

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000


variable {K L : Type} [Field K] [Field L]

/-- Coordinates of weight n, with the square-root ambiguity removed
from the odd slots by a single rescaling of the dual direction. -/
def peakHalf (A B : K) (n : ℕ) (u : DualNumber K) : DualNumber K :=
  ⟨A^(n/2)*u.fst,A^(n/2)*u.snd/B⟩

def peakHalfLabels (A B : K) (y : Fin 31→DualNumber K) (j : Fin 31) :=
  peakHalf A B (32-j.val) (y j)

def peakHalfInput (A B : K) (w : RowInput (DualNumber K)) : RowInput (DualNumber K) :=
  ⟨peakHalf A B 2 w.a,peakHalf A B 3 w.b,peakHalf A B 4 w.d,
    peakHalf A B 6 w.f,peakHalf A B 7 w.g,peakHalf A B 4 w.x,
    peakHalf A B 8 w.t,peakHalf A B 8 w.u,peakHalf A B 12 w.c,
    peakHalf A B 10 w.s,peakHalf A B 11 w.r⟩

theorem peak_half_slot (f : K→+*L) (r : L) (hr : r≠0) (A B : K)
    (hA : r^2=f A) (hB : B≠0) (n : ℕ) (z : DualNumber K)
    (hz : if n%2=0 then z.snd=0 else z.fst=0) :
    let φ := finiteDualScaleMap f 1
    let ψ := finiteDualScaleMap (RingHom.id L) (f B*r)⁻¹
    φ (peakHalf A B n z)=ψ ((TrivSqZeroExt.inlHom L L r)^n * φ z) := by
  let C' := TrivSqZeroExt.inlHom L L
  have h : (TrivSqZeroExt.inlHom L L r)^n=(TrivSqZeroExt.inlHom L L (r^n)) :=
    (map_pow C' r n).symm
  have hb : f B≠0 := (_root_.map_ne_zero f).mpr hB
  dsimp only
  rw [h]
  apply TrivSqZeroExt.ext
  · change f (A^(n/2)*z.fst)=r^n*f z.fst
    by_cases he : n%2=0
    · rw [map_mul,map_pow,←hA,←pow_mul,show 2*(n/2)=n by omega]
    rw [ite_eq_right he] at hz
    rw [hz,map_zero,mul_zero,mul_zero,map_zero]
  change 1*f (A^(n/2)*z.snd/B)=(f B*r)⁻¹*(r^n*(1*f z.snd)+0*f z.fst)
  rw [one_mul,one_mul,zero_mul,add_zero,map_div₀,map_mul,map_pow,←hA,←pow_mul]
  by_cases he : n%2=0
  · rw [ite_eq_left he] at hz
    rw [hz,map_zero,mul_zero,mul_zero,mul_zero,zero_div]
  have hn : r^n=r^(2*(n/2))*r := by rw [←pow_succ,show 2*(n/2)+1=n by omega]
  rw [hn]
  field_simp

theorem peak_half_input (f : K→+*L) (r : L) (hr : r≠0) (A B : K)
    (hA : r^2=f A) (hB : B≠0) (w : RowInput (DualNumber K)) (hw : colors w) :
    let φ := finiteDualScaleMap f 1
    let ψ := finiteDualScaleMap (RingHom.id L) (f B*r)⁻¹
    peakFwd φ (peakHalfInput A B w)=
      peakFwd ψ (peakInput (TrivSqZeroExt.inlHom L L r) (peakFwd φ w)) := by
  obtain ⟨ha,hb,hd,hf,hg,hx,ht,hu,hc,hs,hr'⟩ := hw
  have h := peak_half_slot f r hr A B hA hB
  apply rowInput_ext
  · exact h 2 w.a ha
  · exact h 3 w.b hb
  · exact h 4 w.d hd
  · exact h 6 w.f hf
  · exact h 7 w.g hg
  · exact h 4 w.x hx
  · exact h 8 w.t ht
  · exact h 8 w.u hu
  · exact h 12 w.c hc
  · exact h 10 w.s hs
  exact h 11 w.r hr'

theorem peak_half_inj (f : K→+*L) : Function.Injective (finiteDualScaleMap f 1) := by
  intro x y h
  have h₁ := congrArg TrivSqZeroExt.fst h
  have h₂ := congrArg TrivSqZeroExt.snd h
  change 1*f x.snd=1*f y.snd at h₂
  rw [one_mul,one_mul] at h₂
  exact TrivSqZeroExt.ext (f.injective h₁) (f.injective h₂)

#print axioms peakHalf
#print axioms peakHalfLabels
#print axioms peakHalfInput
#print axioms peak_half_slot
#print axioms peak_half_input
#print axioms peak_half_inj
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

local instance localPeakTransfer (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]

/-- The output is over K itself. The auxiliary square root is used
only to prove a polynomial identity and does not alter the residue field. -/
theorem peak_half_rows (A B : K) (ha : A≠0) (hb : B≠0)
    (y : Fin 31→DualNumber K)
    (hy : ∀ j : Fin 31, if j.val%2=0 then (y j).snd=0 else (y j).fst=0)
    (w : RowInput (DualNumber K)) (hw : colors w)
    (h : rows (NormalB.target y) w=0) :
    rows (NormalB.target (peakHalfLabels A B y)) (peakHalfInput A B w)=0 := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (f A) (by decide : 0<2)
  have h₀ : r≠0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ)≠0)] at hr
    exact ((_root_.map_ne_zero f).mpr ha) hr.symm
  let φ := finiteDualScaleMap f 1
  let ψ := finiteDualScaleMap (RingHom.id L) (f B*r)⁻¹
  let t : DualNumber L := ⟨r,0⟩
  have hy' : φ ∘ peakHalfLabels A B y=ψ ∘ peakLabels t (φ ∘ y) := by
    funext j
    have hpar : (32-j.val)%2=j.val%2 := by omega
    exact peak_half_slot f r h₀ A B hr hb (32-j.val) (y j) (by rw [hpar];exact hy j)
  have hw' : peakFwd φ (peakHalfInput A B w)=peakFwd ψ (peakInput t (peakFwd φ w)) :=
    peak_half_input f r h₀ A B hr hb w hw
  have h' : rows (NormalB.target (φ ∘ y)) (peakFwd φ w)=0 := by
    funext j
    rw [←peak_rows_map,h,Pi.zero_apply,map_zero,Pi.zero_apply]
  have hh := peak_dual_vanish r h₀ (φ ∘ y) (peakFwd φ w) h'
  change rows (NormalB.target (peakLabels t (φ ∘ y))) (peakInput t (peakFwd φ w))=0 at hh
  funext j
  apply peak_half_inj f
  rw [peak_rows_map,hy',hw',←peak_rows_map,hh,Pi.zero_apply,map_zero,Pi.zero_apply,map_zero]

#print axioms peak_half_rows
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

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


def secondPeakLabels (A B : PencilSource) :=
  peakHalfLabels A B (secondDualTargetLabels secondOriginalTargetLabels)

def secondPeakInput (A B : PencilSource) := peakHalfInput A B secondOriginalDualRow

theorem second_peak_rows (A B : PencilSource) (ha : A≠0) (hb : B≠0) :
    rows (NormalB.target (secondPeakLabels A B)) (secondPeakInput A B)=0 := by
  refine peak_half_rows _ _ ha hb _ ?_ _ second_original_colors secondOriginalDual_rows_zero
  intro j
  unfold secondDualTargetLabels
  by_cases hz : j.val%2=0
  · simp only [hz,ite_true];rfl
  simp only [hz,ite_false];rfl

#print axioms secondPeakLabels
#print axioms secondPeakInput
#print axioms second_peak_rows

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000


local instance localPeakModel (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]

def peakFst : DualNumber K→+*K where
  toFun x := x.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

structure PeakData (v : Valuation K Γ) (y : Fin 31→DualNumber K)
    (w : RowInput (DualNumber K)) : Prop where
  solve : rows (NormalB.target y) w=0
  pure : colors w
  labels : ∀ j : Fin 31, if j.val%2=0 then (y j).snd=0 else (y j).fst=0
  first : ∀ j : Fin 31, v (y j).fst<1
  second : v (y 29).snd≤1
  rest : ∀ j : Fin 31, j≠29 → v (y j).snd<1
  a : v w.a.fst≤1
  b : v w.b.snd≤1
  d : v w.d.fst≤1
  f : v w.f.fst≤1
  g : v w.g.snd≤1
  direction : v (y 29).snd=1 ∨ v w.b.snd=1 ∨ v w.g.snd=1

theorem PeakData.even {v : Valuation K Γ} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} (h : PeakData v y w) :
    Peak.Model v (NormalB.target (peakFst ∘ y)) (peakFwd peakFst w) := by
  have hb : v w.b.fst≤1 := by rw [h.pure.2.1,map_zero];exact zero_le
  have hg : v w.g.fst≤1 := by rw [h.pure.2.2.2.2.1,map_zero];exact zero_le
  refine ⟨NormalB.target_top _,?_,h.a,hb,h.d,h.f,hg,?_⟩
  · intro j
    rw [peak_target_coeff]
    exact h.first j
  funext j
  rw [←peak_rows_map,h.solve,Pi.zero_apply,map_zero,Pi.zero_apply]

omit [CharZero K] in
theorem peak_scale_color (A B : K) (w : RowInput (DualNumber K)) (h : colors w) :
    colors (peakHalfInput A B w) := by
  obtain ⟨a,b,d,f,g,x,t,u,c,s,r⟩ := h
  simp only [colors,peakHalfInput,peakHalf,a,b,d,f,g,x,t,u,c,s,r,mul_zero,zero_div]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [CharZero K] in
theorem peak_scaled_target (v : Valuation K Γ) (A B : K) (hA : 0<v A) (hs : v A<1)
    (hb : v A≤v B) (y : Fin 31→K) (hy : ∀ j, v (y j)≤1) :
    let z := peakHalfLabels A B (secondDualTargetLabels y)
    (∀ j : Fin 31, v (z j).fst<1) ∧ (∀ j : Fin 31, j≠29 → v (z j).snd<1) := by
  dsimp only
  constructor
  · intro j
    unfold peakHalfLabels peakHalf secondDualTargetLabels
    by_cases h : j.val%2=0
    · simp only [h]
      change v (A^((32-j.val)/2)*y j)<1
      rw [map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le (hy j)).trans_lt (pow_lt_one₀ hA.le hs (by omega))
    simp only [h]
    change v (A^((32-j.val)/2)*0)<1
    rw [mul_zero,map_zero];exact zero_lt_one
  intro j hj
  unfold peakHalfLabels peakHalf secondDualTargetLabels
  by_cases h : j.val%2=0
  · simp only [h]
    change v (A^((32-j.val)/2)*0/B)<1
    rw [mul_zero,zero_div,map_zero];exact zero_lt_one
  · simp only [h]
    have hj' : j.val≠29 := fun he=>hj (Fin.ext he)
    have h2 : 1<(32-j.val)/2 := by omega
    change v (A^((32-j.val)/2)*y j/B)<1
    rw [map_div₀,map_mul,map_pow]
    apply (div_lt_one₀ (hA.trans_le hb)).mpr
    refine (mul_le_of_le_one_right zero_le (hy j)).trans_lt (lt_of_lt_of_le ?_ hb)
    rw [←Nat.sub_add_cancel h2.le,pow_succ]
    exact mul_lt_of_lt_one_left hA (pow_lt_one₀ hA.le hs (by omega))

#print axioms peakFst
#print axioms PeakData
#print axioms PeakData.even
#print axioms peak_scale_color
#print axioms peak_scaled_target
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

variable {K L Γ Δ : Type} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

structure PeakOver (v : Valuation K Γ) (f : K→+*L) (u : Valuation L Δ) : Prop where
  le : ∀ x y, u (f x)≤u (f y) ↔ v x≤v y

namespace PeakOver
variable {v : Valuation K Γ} {f : K→+*L} {u : Valuation L Δ} (h : PeakOver v f u)

include h
theorem lt (x y : K) : u (f x)<u (f y) ↔ v x<v y := by
  rw [←not_le,←not_le,h.le]

theorem eq (x y : K) : u (f x)=u (f y) ↔ v x=v y := by
  rw [le_antisymm_iff,le_antisymm_iff,h.le,h.le]

theorem lt_one (x : K) : u (f x)<1 ↔ v x<1 := by
  simpa only [map_one] using h.lt x 1

theorem le_one (x : K) : u (f x)≤1 ↔ v x≤1 := by
  simpa only [map_one] using h.le x 1

theorem eq_one (x : K) : u (f x)=1 ↔ v x=1 := by
  simpa only [map_one] using h.eq x 1

end PeakOver

/-- Extend the given place, preserving all weak and strict comparisons
on the original field. No assumption on a residue extension is made. -/
theorem peak_over_exists {D : Type} [CommRing D] [IsLocalRing D]
    (v : Valuation K Γ) (i : D→+*K) (hi : Function.Injective i)
    (hv : ∀ x, (∃ d, i d=x) ↔ v x≤1) (f : K→+*L) :
    ∃ U : ValuationSubring L, PeakOver v f U.valuation := by
  let m := f.comp i
  obtain ⟨U,hu,hl⟩ := IsLocalRing.exists_factor_valuationRing m
  let g := m.codRestrict U.toSubring hu
  let w := U.valuation
  have below (d : D) : w (f (i d))≤1 := U.valuation_le_one (g d)
  have unit (d : D) : w (f (i d))=1 ↔ v (i d)=1 := by
    change U.valuation (g d : U)=1 ↔ _
    rw [←residue_unit v i hi hv,IsLocalRing.residue_ne_zero_iff_isUnit,
      ←U.valuation_eq_one_iff]
    exact ⟨isUnit_of_map_unit g d,fun h=>h.map g⟩
  have cut (x : K) : w (f x)≤1 ↔ v x≤1 := by
    constructor
    · intro he
      by_contra! hn
      have hp := zero_lt_one.trans hn
      have hx := (_root_.map_ne_zero v).mp hp.ne'
      have h₀ : v x⁻¹<1 := by rw [map_inv₀];exact (inv_lt_one₀ hp).mpr hn
      obtain ⟨d,hd⟩ := (hv _).mpr h₀.le
      have hw : w (f (i d))=1 := by
        refine le_antisymm (below d) ?_
        refine le_trans ?_ (mul_le_of_le_one_left zero_le he)
        rw [←map_mul,←map_mul,hd,mul_inv_cancel₀ hx,map_one,map_one]
      have hh := (unit d).mp hw
      rw [hd] at hh
      exact h₀.ne hh
    intro he
    obtain ⟨d,rfl⟩ := (hv _).mpr he
    exact below d
  refine ⟨U,?_⟩
  constructor
  intro x y
  by_cases hy : y=0
  · subst y
    simp
  have p := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hy)
  have q := pos_iff_ne_zero.mpr ((_root_.map_ne_zero w).mpr ((_root_.map_ne_zero f).mpr hy))
  have h := cut (x/y)
  rw [map_div₀,map_div₀,map_div₀,div_le_one₀ q,div_le_one₀ p] at h
  exact h

#print axioms PeakOver
#print axioms PeakOver.lt
#print axioms PeakOver.eq
#print axioms PeakOver.lt_one
#print axioms PeakOver.le_one
#print axioms PeakOver.eq_one
#print axioms peak_over_exists
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
