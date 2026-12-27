import SecondPoleLinkPeakOver
import FirstPeakLow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000


local instance localPeakBuild (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

omit [CharZero K] in
theorem peak_max3 (x y z : K) :
    ∃ B, v B=max (max (v x) (v y)) (v z) := by
  rcases max_choice (v x) (v y) with h|h
  · rw [h]
    rcases max_choice (v x) (v z) with e|e
    · exact ⟨x,e.symm⟩
    exact ⟨z,e.symm⟩
  rw [h]
  rcases max_choice (v y) (v z) with e|e
  · exact ⟨y,e.symm⟩
  exact ⟨z,e.symm⟩

theorem peak_frame (y : Fin 31→K) (w : RowInput (DualNumber K)) (hw : colors w)
    (solve : rows (NormalB.target (secondDualTargetLabels y)) w=0)
    (hy : ∀ j, v (y j)≤1) (h29 : v (y 29)=1)
    (A : K) (hA : A≠0) (hs : v A<1)
    (ha : v (A*w.a.fst)≤1) (hd : v (A^2*w.d.fst)≤1) (hf : v (A^3*w.f.fst)≤1) :
    ∃ B : K, B≠0 ∧ v A≤v B ∧
      PeakData v (peakHalfLabels A B (secondDualTargetLabels y)) (peakHalfInput A B w) := by
  obtain ⟨B,hB⟩ := peak_max3 v A (A*w.b.snd) (A^3*w.g.snd)
  have h₀ : v A≤v B := (le_max_left _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₁ : v (A*w.b.snd)≤v B := (le_max_right _ _).trans ((le_max_left _ _).trans hB.ge)
  have h₂ : v (A^3*w.g.snd)≤v B := (le_max_right _ _).trans hB.ge
  have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hA)
  have hb := hp.trans_le h₀
  have hb0 := (_root_.map_ne_zero v).mp hb.ne'
  obtain ⟨he,ho⟩ := peak_scaled_target v A B hp hs h₀ y hy
  let Y := peakHalfLabels A B (secondDualTargetLabels y)
  let u := peakHalfInput A B w
  have h29' : v (Y 29).snd=v A/v B := by
    change v (A^1*y 29/B)=_
    rw [pow_one,map_div₀,map_mul,h29,mul_one]
  have h9 : v u.b.snd=v (A*w.b.snd)/v B := by
    change v (A^1*w.b.snd/B)=_
    rw [pow_one,map_div₀]
  have h7 : v u.g.snd=v (A^3*w.g.snd)/v B := map_div₀ v _ _
  have h10 : v u.a.fst≤1 := by
    change v (A^1*w.a.fst)≤1
    rwa [pow_one]
  have hsolve : rows (NormalB.target Y) u=0 := by
    refine peak_half_rows A B hA hb0 _ ?_ w hw solve
    intro j
    by_cases k : j.val%2=0 <;> simp [secondDualTargetLabels,k]
  have hlabels (j : Fin 31) : if j.val%2=0 then (Y j).snd=0 else (Y j).fst=0 := by
    by_cases k : j.val%2=0 <;> simp [Y,peakHalfLabels,peakHalf,secondDualTargetLabels,k]
  refine ⟨B,hb0,h₀,hsolve,peak_scale_color A B w hw,hlabels,
    he,h29'.le.trans ((div_le_one₀ hb).mpr h₀),ho,h10,
    h9.le.trans ((div_le_one₀ hb).mpr h₁),hd,hf,h7.le.trans ((div_le_one₀ hb).mpr h₂),?_⟩
  change v (Y 29).snd=1 ∨ v u.b.snd=1 ∨ v u.g.snd=1
  rw [h29',h9,h7]
  have eq (x : K) (h : v B=v x) : v x/v B=1 := by rw [←h,div_self hb.ne']
  rcases max_choice (v A) (v (A*w.b.snd)) with h|h
  · rw [h] at hB
    rcases max_choice (v A) (v (A^3*w.g.snd)) with h|h
    · exact Or.inl (eq _ (hB.trans h))
    exact Or.inr (Or.inr (eq _ (hB.trans h)))
  rw [h] at hB
  rcases max_choice (v (A*w.b.snd)) (v (A^3*w.g.snd)) with h|h
  · exact Or.inr (Or.inl (eq _ (hB.trans h)))
  exact Or.inr (Or.inr (eq _ (hB.trans h)))

#print axioms peak_max3
#print axioms peak_frame
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

theorem peak_take_root {x : Γ} (n : ℕ) (h : x^n<1) : x<1 := by
  by_contra! he
  exact h.not_ge (one_le_pow₀ he)

theorem peak_take_weak_root {x : Γ} {n : ℕ} (hn : n≠0) (h : x^n≤1) : x≤1 := by
  by_contra! he
  exact (one_lt_pow₀ he hn).not_ge h

theorem peak_six_root (a d f A : K) (h : peakSix (v a) (v d) (v f))
    (hr : A^3=f⁻¹) :
    A≠0 ∧ v A<1 ∧ v (A*a)<1 ∧ v (A^2*d)≤1 ∧ A^3*f=1 := by
  have hp := zero_lt_one.trans h.1
  have hn := (_root_.map_ne_zero v).mp hp.ne'
  have hr' : v A^3=(v f)⁻¹ := by rw [←map_pow,hr,map_inv₀]
  refine ⟨?_,peak_take_root 3 (hr'.trans_lt ((inv_lt_one₀ hp).mpr h.1)),?_,?_,?_⟩
  · intro he
    rw [he,zero_pow (by decide : (3:ℕ)≠0)] at hr
    exact inv_ne_zero hn hr.symm
  · apply peak_take_root 3
    rw [map_mul,mul_pow,hr',mul_comm,←div_eq_mul_inv]
    exact (div_lt_one₀ hp).mpr h.2.1
  · apply peak_take_weak_root (by decide : (3:ℕ)≠0)
    rw [map_mul,map_pow,mul_pow,←pow_mul,show 2*3=3*2 by decide,pow_mul,
      hr',inv_pow,mul_comm,←div_eq_mul_inv]
    exact (div_le_one₀ (pow_pos hp _)).mpr h.2.2
  rw [hr,inv_mul_cancel₀ hn]

theorem peak_eight_root (a d f A : K) (h : peakEight (v a) (v d) (v f))
    (hr : A^2=d⁻¹) :
    A≠0 ∧ v A<1 ∧ v (A*a)<1 ∧ A^2*d=1 ∧ v (A^3*f)<1 := by
  have hp := zero_lt_one.trans h.1
  have hn := (_root_.map_ne_zero v).mp hp.ne'
  have hr' : v A^2=(v d)⁻¹ := by rw [←map_pow,hr,map_inv₀]
  refine ⟨?_,peak_take_root 2 (hr'.trans_lt ((inv_lt_one₀ hp).mpr h.1)),?_,?_,?_⟩
  · intro he
    rw [he,zero_pow (by decide : (2:ℕ)≠0)] at hr
    exact inv_ne_zero hn hr.symm
  · apply peak_take_root 2
    rw [map_mul,mul_pow,hr',mul_comm,←div_eq_mul_inv]
    exact (div_lt_one₀ hp).mpr h.2.1
  · rw [hr,inv_mul_cancel₀ hn]
  apply peak_take_root 2
  rw [map_mul,map_pow,mul_pow,←pow_mul,show 3*2=2*3 by decide,pow_mul,
    hr',inv_pow,mul_comm,←div_eq_mul_inv]
  exact (div_lt_one₀ (pow_pos hp _)).mpr h.2.2

#print axioms peak_take_root
#print axioms peak_take_weak_root
#print axioms peak_six_root
#print axioms peak_eight_root
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000


local instance localPeakMap (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
variable {K L Γ Δ : Type} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

def peakUp (f : K→+*L) (w : RowInput (DualNumber K)) :=
  peakFwd (finiteDualScaleMap f 1) w

theorem peak_lift_colors (f : K→+*L) (w : RowInput (DualNumber K)) (h : colors w) :
    colors (peakUp f w) := by
  have even (x : DualNumber K) (hx : x.snd=0) :
      (finiteDualScaleMap f 1 x).snd=0 := by
    change 1*f x.snd=0
    rw [hx,map_zero,one_mul]
  have odd (x : DualNumber K) (hx : x.fst=0) :
      (finiteDualScaleMap f 1 x).fst=0 := by
    change f x.fst=0
    rw [hx,map_zero]
  obtain ⟨a,b,d,l,g,x,t,u,c,s,r⟩ := h
  exact ⟨even _ a,odd _ b,even _ d,even _ l,odd _ g,even _ x,even _ t,
    even _ u,even _ c,even _ s,odd _ r⟩

theorem peak_lift_labels (f : K→+*L) (y : Fin 31→K) :
    finiteDualScaleMap f 1 ∘ secondDualTargetLabels y=secondDualTargetLabels (f ∘ y) := by
  funext j
  simp only [Function.comp_apply,secondDualTargetLabels]
  by_cases k : j.val%2=0
  · simp only [k]
    apply TrivSqZeroExt.ext
    · rfl
    change 1*f 0=0
    rw [map_zero,one_mul]
  simp only [k]
  apply TrivSqZeroExt.ext
  · exact map_zero f
  exact one_mul _

theorem peak_lift_rows [CharZero K] [CharZero L] (f : K→+*L)
    (y : Fin 31→K) (w : RowInput (DualNumber K))
    (h : rows (NormalB.target (secondDualTargetLabels y)) w=0) :
    rows (NormalB.target (secondDualTargetLabels (f ∘ y))) (peakUp f w)=0 := by
  funext j
  rw [←peak_lift_labels,peakUp,←peak_rows_map,h,Pi.zero_apply,map_zero,Pi.zero_apply]

namespace PeakOver
variable {v : Valuation K Γ} {f : K→+*L} {u : Valuation L Δ} (h : PeakOver v f u)
include h

theorem one_lt (x : K) : 1<u (f x) ↔ 1<v x := by simpa only [map_one] using h.lt 1 x

theorem six (a d g : K) (h₆ : peakSix (v a) (v d) (v g)) :
    peakSix (u (f a)) (u (f d)) (u (f g)) := by
  refine ⟨(h.one_lt g).mpr h₆.1,?_,?_⟩
  · rw [←map_pow,←map_pow,h.lt,map_pow]
    exact h₆.2.1
  rw [←map_pow,←map_pow,←map_pow,←map_pow,h.le,map_pow,map_pow]
  exact h₆.2.2

theorem eight (a d g : K) (h₈ : peakEight (v a) (v d) (v g)) :
    peakEight (u (f a)) (u (f d)) (u (f g)) := by
  refine ⟨(h.one_lt d).mpr h₈.1,?_,?_⟩
  · rw [←map_pow,←map_pow,h.lt,map_pow]
    exact h₈.2.1
  rw [←map_pow,←map_pow,←map_pow,←map_pow,h.lt,map_pow,map_pow]
  exact h₈.2.2

end PeakOver

#print axioms peakUp
#print axioms peak_lift_colors
#print axioms peak_lift_labels
#print axioms peak_lift_rows
#print axioms PeakOver.one_lt
#print axioms PeakOver.six
#print axioms PeakOver.eight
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


/-- Normalize the first-order column independently of the even
section. Its chosen weight is attained by Y29, the ninth input or G. -/
theorem second_peak_frame (q : SecondActualPrime) (A : PencilSource)
    (hA : A≠0) (hs : secondV q A<1)
    (ha : secondV q (A*secondOriginalEvenRow.a)≤1)
    (hd : secondV q (A^2*secondOriginalEvenRow.d)≤1)
    (hf : secondV q (A^3*secondOriginalEvenRow.f)≤1) :
    ∃ B : PencilSource, B≠0 ∧ secondV q A≤secondV q B ∧
      PeakData (secondV q) (secondPeakLabels A B) (secondPeakInput A B) := by
  refine peak_frame (secondV q) secondOriginalTargetLabels secondOriginalDualRow
    second_original_colors secondOriginalDual_rows_zero (second_target_integral q) ?_
    A hA hs ha hd hf
  rw [secondV,secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]

theorem second_peak_tenth (q : SecondActualPrime)
    (h : peakTen (secondV q secondOriginalEvenRow.a) (secondV q secondOriginalEvenRow.d)
      (secondV q secondOriginalEvenRow.f)) :
    let v := secondV q
    let A := secondOriginalEvenRow.a⁻¹
    v A<1 ∧ ∃ B : PencilSource, B≠0 ∧ v A≤v B ∧
      PeakData v (secondPeakLabels A B) (secondPeakInput A B) ∧
      (secondPeakInput A B).a.fst=1 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let A := z.a⁻¹
  have hp := zero_lt_one.trans h.1
  have ha := (_root_.map_ne_zero v).mp hp.ne'
  have hs : v A<1 := by
    change v z.a⁻¹<1
    rw [map_inv₀]
    exact (inv_lt_one₀ hp).mpr h.1
  have he : A*z.a=1 := inv_mul_cancel₀ ha
  have scale (x : PencilSource) (j : ℕ) (hx : v x≤v z.a^j) : v (A^j*x)≤1 := by
    unfold A
    rw [map_mul,map_pow,map_inv₀,inv_pow,mul_comm,←div_eq_mul_inv]
    exact (div_le_one₀ (pow_pos hp _)).mpr hx
  obtain ⟨B,hb,hA,H⟩ := second_peak_frame q A (inv_ne_zero ha) hs
    (show v (A*z.a)≤1 by rw [he,map_one]) (scale _ 2 h.2.1) (scale _ 3 h.2.2)
  refine ⟨hs,B,hb,hA,H,?_⟩
  change A^1*z.a=1
  rwa [pow_one]

#print axioms second_peak_frame
#print axioms second_peak_tenth



open MultiplicationBudget.BReflection.GeometricMass

theorem second_peak_center (q : SecondActualPrime) : CenteredAtZero (secondV q) := by
  constructor
  · change secondV q (fieldEmbedding familyTwo familyTwo_injective
      (algebraMap PencilBase PencilField X))<1
    rw [fieldEmbedding_poly,baseEmbedding_X]
    exact secondAdic_trueParam_small q
  intro a ha
  change secondV q (fieldEmbedding familyTwo familyTwo_injective
    (algebraMap PencilBase PencilField (C a)))=1
  rw [fieldEmbedding_poly]
  exact secondAdic_constant_unit q ha

variable {Ω : Type} [Field Ω] (f : PencilSource→+*Ω)

theorem second_peak_above (q : SecondActualPrime) :
    ∃ U : ValuationSubring Ω, PeakOver (secondV q) f U.valuation := by
  exact peak_over_exists (secondV q) (primeToField (secondIdeal q))
    (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) f

theorem second_peak_center_above (q : SecondActualPrime) (U : ValuationSubring Ω)
    (hu : PeakOver (secondV q) f U.valuation) :
    letI := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
    CenteredAtZero U.valuation := by
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have h := second_peak_center q
  exact ⟨(hu.lt_one _).mpr h.small,fun a ha=>(hu.eq_one _).mpr (h.unit a ha)⟩

def secondPeakTargetAt (A B : Ω) :=
  peakHalfLabels A B (secondDualTargetLabels (f ∘ secondOriginalTargetLabels))

def secondPeakInputAt (A B : Ω) :=
  peakHalfInput A B (peakUp f secondOriginalDualRow)

variable [CharZero Ω]

theorem second_peak_frame_above (q : SecondActualPrime) (U : ValuationSubring Ω)
    (hu : PeakOver (secondV q) f U.valuation)
    (A : Ω) (hA : A≠0) (hs : U.valuation A<1)
    (ha : U.valuation (A*f secondOriginalEvenRow.a)≤1)
    (hd : U.valuation (A^2*f secondOriginalEvenRow.d)≤1)
    (hf : U.valuation (A^3*f secondOriginalEvenRow.f)≤1) :
    ∃ B : Ω, B≠0 ∧ U.valuation A≤U.valuation B ∧
      PeakData U.valuation (secondPeakTargetAt f A B) (secondPeakInputAt f A B) := by
  refine peak_frame _ (f ∘ secondOriginalTargetLabels) (peakUp f secondOriginalDualRow)
    (peak_lift_colors f _ second_original_colors)
    (peak_lift_rows f _ _ secondOriginalDual_rows_zero)
    (fun j=>(hu.le_one _).mpr (second_target_integral q j)) ?_ A hA hs ha hd hf
  apply (hu.eq_one _).mpr
  rw [secondV,secondAdic_target_exact,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero]

#print axioms second_peak_center
#print axioms second_peak_above
#print axioms second_peak_center_above
#print axioms secondPeakTargetAt
#print axioms secondPeakInputAt
#print axioms second_peak_frame_above



open MultiplicationBudget.BReflection.GeometricMass

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (f : PencilSource→+*Ω)

theorem second_peak_sixth (q : SecondActualPrime)
    (h : peakSix (secondV q secondOriginalEvenRow.a) (secondV q secondOriginalEvenRow.d)
      (secondV q secondOriginalEvenRow.f)) :
    ∃ (U : ValuationSubring Ω) (A B : Ω), PeakOver (secondV q) f U.valuation ∧
      A^3=(f secondOriginalEvenRow.f)⁻¹ ∧ A≠0 ∧ U.valuation A<1 ∧
      B≠0 ∧ U.valuation A≤U.valuation B ∧
      PeakData U.valuation (secondPeakTargetAt f A B) (secondPeakInputAt f A B) ∧
      U.valuation (secondPeakInputAt f A B).a.fst<1 ∧
      (secondPeakInputAt f A B).f.fst=1 ∧
      (U.valuation (secondPeakInputAt f A B).t.fst≤1 →
        U.valuation (secondPeakInputAt f A B).s.fst≤1) := by
  let z := secondOriginalEvenRow
  obtain ⟨U,hu⟩ := second_peak_above f q
  let v := U.valuation
  obtain ⟨A,hA⟩ := IsAlgClosed.exists_pow_nat_eq (f z.f)⁻¹ (by decide : 0<3)
  have h' := hu.six z.a z.d z.f h
  obtain ⟨h₀,hs,ha,hd,hf⟩ := peak_six_root v _ _ _ A h' hA
  have he : v (A^3*f z.f)=1 := by rw [hf,map_one]
  obtain ⟨B,hb,hb',H⟩ := second_peak_frame_above f q U hu A h₀ hs ha.le hd he.le
  refine ⟨U,A,B,hu,hA,h₀,hs,hb,hb',H,?_,hf,?_⟩
  · change v (A^1*f z.a)<1
    rwa [pow_one]
  intro ht
  let _ := (f.comp (algebraMap PencilField PencilSource)).toAlgebra
  have hc : CenteredAtZero v := second_peak_center_above f q U hu
  exact (H.even.low_integral hc ht (Or.inr (Or.inl he))).1

theorem second_peak_eighth (q : SecondActualPrime)
    (h : peakEight (secondV q secondOriginalEvenRow.a) (secondV q secondOriginalEvenRow.d)
      (secondV q secondOriginalEvenRow.f)) :
    ∃ (U : ValuationSubring Ω) (A B : Ω), PeakOver (secondV q) f U.valuation ∧
      A^2=(f secondOriginalEvenRow.d)⁻¹ ∧ A≠0 ∧ U.valuation A<1 ∧
      B≠0 ∧ U.valuation A≤U.valuation B ∧
      PeakData U.valuation (secondPeakTargetAt f A B) (secondPeakInputAt f A B) ∧
      U.valuation (secondPeakInputAt f A B).a.fst<1 ∧
      (secondPeakInputAt f A B).d.fst=1 ∧
      U.valuation (secondPeakInputAt f A B).f.fst<1 := by
  let z := secondOriginalEvenRow
  obtain ⟨U,hu⟩ := second_peak_above f q
  let v := U.valuation
  obtain ⟨A,hA⟩ := IsAlgClosed.exists_pow_nat_eq (f z.d)⁻¹ (by decide : 0<2)
  have h' := hu.eight z.a z.d z.f h
  obtain ⟨h₀,hs,ha,hd,hf⟩ := peak_eight_root v _ _ _ A h' hA
  have he : v (A^2*f z.d)=1 := by rw [hd,map_one]
  obtain ⟨B,hb,hb',H⟩ := second_peak_frame_above f q U hu A h₀ hs ha.le he.le hf.le
  refine ⟨U,A,B,hu,hA,h₀,hs,hb,hb',H,?_,hd,hf⟩
  change v (A^1*f z.a)<1
  rwa [pow_one]

#print axioms second_peak_sixth
#print axioms second_peak_eighth

end
end MultiplicationBudget.BReflection.Semilinear
