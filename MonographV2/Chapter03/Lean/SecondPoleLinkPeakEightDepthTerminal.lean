import SecondPoleLinkPeakEightDepthCubic
import SecondPoleLinkPeakEightAffine
import SecondPoleLinkPeakExtraOcticSpeed
import SecondPoleLinkPeakExtraDepthFast
import SecondPoleLinkPeakEightRegions

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]
variable {Γ R : Type} [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R]
  {v : Valuation K Γ} {i : R→+*K} {d : Input K} {p : Point R}
  {δ I J : Γ} {Q D E F : ℕ→K}
local notation "ρ" => IsLocalRing.residue R

open Final

/-- Separate the coefficients of the two displacements by sampling
with the other one zero. This does not divide by a displacement. -/
theorem FitInput.probe [CharZero K] (h : FitInput v i d p δ I J Q D E F)
    (s r : K) (hs : v (d.μ^2*s)≤v d.z.a) (hr : v (d.μ^2*r)≤v d.z.b) :
    v (d.μ^3*(termC3 d.V d.W d.P+2*s*termM3 d.V d.W+2*r*termN3 d.V d.W)/
      (d.z.a*d.z.b))≤1 := by
  have na := h.src.na
  have nb := h.src.nb
  have nm := h.src.nm
  obtain ⟨a,ha⟩ := (h.hv (d.μ^2*s/d.z.a)).mpr
    (by rw [map_div₀,div_le_one₀ (v.pos_iff.mpr na)];exact hs)
  obtain ⟨b,hb⟩ := (h.hv (d.μ^2*r/d.z.b)).mpr
    (by rw [map_div₀,div_le_one₀ (v.pos_iff.mpr nb)];exact hr)
  have calc0 (c : K) (hc : v (d.μ^3*c)≤1) :
      v (d.μ^6*(6*row3 d.T d.V d.W d.P d.L d.O 0 c s r)/(d.z.a*d.z.b))≤1 := by
    have u := h.radius
    have k : Radius v d.μ (v d.z.a) (v d.z.b) d.z 0 c s r :=
      ⟨u.cond,u.num,u.label,u.a,u.b,u.f,u.g,⟨hs⟩,⟨hr⟩,u.e,u.d,by rw [mul_zero,map_zero];exact zero_le,hc⟩
    have e := observe10 na nb k h.ab h.tail h.link h.data (k.band h.data.scale h.ai h.bj)
    refine (Near.of_gap ?_ e).le
    obtain ⟨z,hz⟩ := (h.hv _).mpr hc
    let w := {p with s:=a,r:=b,t:=0,c:=z}
    apply (h.hv _).mp
    refine ⟨value10 w,?_⟩
    rw [map10]
    have y := h.image
    have eq := congrArg (fun m : Point K => {m with s:=i a,r:=i b,t:=i 0,c:=i z}) y
    simp only [ha,hb,hz,map_zero,sample] at eq
    simpa only [w,sample,Point.map,ha,hb,hz,map_zero,mul_zero] using congrArg value10 eq
  have u := calc0 d.cc (by rw [Input.cc,mul_inv_cancel₀ (pow_ne_zero _ nm),map_one])
  have z := calc0 0 (by rw [mul_zero,map_zero];exact zero_le)
  have k := v.map_sub_le u z
  rw [show d.μ^6*(6*row3 d.T d.V d.W d.P d.L d.O 0 d.cc s r)/(d.z.a*d.z.b)-
      d.μ^6*(6*row3 d.T d.V d.W d.P d.L d.O 0 0 s r)/(d.z.a*d.z.b)=
      6*(d.μ^3*(termC3 d.V d.W d.P+2*s*termM3 d.V d.W+2*r*termN3 d.V d.W)/
        (d.z.a*d.z.b)) by
      unfold row3 Input.cc
      field_simp
      ring,map_mul,h.unit 6,one_mul] at k
  exact k

#print axioms FitInput.probe
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]
variable {Γ R : Type} [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R]
  {v : Valuation K Γ} {i : R→+*K} {d : Input K} {p : Point R}
  {δ I J : Γ} {Q D E F : ℕ→K}
local notation "ρ" => IsLocalRing.residue R

open Final

def Input.err (d : Input K) := (d.μ^2*(d.Y 30*d.V 2/8-d.V 0))/3

theorem FitInput.err [CharZero K] (h : FitInput v i d p δ I J Q D E F) : v d.err≤1 := by
  have k := h.data
  have b : v (d.μ*d.V 2)≤I := by
    have e : v (d.μ^1*d.V 2)≤I := k.v6.line.bound k.scale.small.le
    rwa [pow_one] at e
  have y : v (d.Y 30)≤I := by
    rw [k.source.tag2,map_mul]
    exact (mul_le_of_le_one_left zero_le (k.target 30)).trans k.z
  have a : v (d.μ^2*d.V 0)≤1 := k.v8.line.bound k.scale.small.le
  rw [Input.err,map_div₀,h.unit 3,div_one,mul_sub,←mul_div_assoc,
    show d.μ^2*(d.Y 30*d.V 2)=d.μ*d.Y 30*(d.μ*d.V 2) by ring]
  apply v.map_sub_le _ a
  rw [map_div₀,h.unit 8,div_one]
  exact (k.product_bound y b).le

variable [CharZero K]

theorem FitInput.multipliers (h : FitInput v i d p δ I J Q D E F) :
    v (2*d.μ*termM3 d.V d.W/d.z.b)≤1 ∧ v (2*d.μ*termN3 d.V d.W/d.z.a)≤1 := by
  have na := h.src.na
  have nb := h.src.nb
  have nm := h.src.nm
  have z : v (d.μ^2*0)=0 := by rw [mul_zero,map_zero]
  have u (x : K) : d.μ^2*(x/d.μ^2)=x := mul_div_cancel₀ x (pow_ne_zero _ nm)
  have zs := h.probe 0 0 (z.le.trans zero_le) (z.le.trans zero_le)
  have a := h.probe (d.z.a/d.μ^2) 0 (by rw [u]) (z.le.trans zero_le)
  have b := h.probe 0 (d.z.b/d.μ^2) (z.le.trans zero_le) (by rw [u])
  constructor
  · convert v.map_sub_le a zs using 2
    field_simp
    ring
  convert v.map_sub_le b zs using 2
  field_simp
  ring

theorem Source.mixed_contact (s : Source d)
    (z : d.P 3-d.P 8*d.V 3=d.Z 0+d.P 11*d.V 0) :
    termC3 d.V d.W d.P+d.m0/8=d.P 11*(d.Y 30*d.V 2/8-d.V 0) := by
  have k := s.data
  unfold termC3 Input.m0 Upper.c0 Upper.d0
  rw [k.solveV2,k.solveV3,k.solveW2,k.solveW3,k.tag2,k.tag3]
  linear_combination -z

theorem FitInput.lift10 (h : FitInput v i d p δ I J Q D E F)
    (z : d.P 3-d.P 8*d.V 3=d.Z 0+d.P 11*d.V 0) :
    v (d.chart.c10+d.chart.b0)≤max (v d.chart.S) (max (v d.chart.Z) (v d.chart.e)) := by
  have na := h.src.na
  have nb := h.src.nb
  have nm := h.src.nm
  have k : d.chart.c10+d.chart.b0=
      d.chart.S*(2*d.μ*termM3 d.V d.W/d.z.b)+
      (d.chart.Z*(2*d.μ*termN3 d.V d.W/d.z.a)+d.chart.e*d.err) := by
    have m := h.src.mixed_contact z
    rw [h.src.root] at m
    simp only [Chart.e,Input.chart,Slice.contact,Input.f10,poleSlice10,Input.cc,Input.err]
    linear_combination (norm := (field_simp;ring)) (d.μ^3/(d.z.a*d.z.b))*m
  obtain ⟨a,b⟩ := h.multipliers
  rw [k]
  refine (v.map_add _ _).trans (max_le_max ?_ ((v.map_add _ _).trans (max_le_max ?_ ?_)))
  · rw [map_mul];exact mul_le_of_le_one_right zero_le a
  · rw [map_mul];exact mul_le_of_le_one_right zero_le b
  rw [map_mul];exact mul_le_of_le_one_right zero_le h.err

#print axioms Input.err
#print axioms FitInput.err
#print axioms FitInput.multipliers
#print axioms Source.mixed_contact
#print axioms FitInput.lift10
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]
variable {Γ R : Type} [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R]
  {v : Valuation K Γ} {i : R→+*K} {d : Input K} {p : Point R}
  {δ I J : Γ} {Q D E F : ℕ→K}
local notation "ρ" => IsLocalRing.residue R

open Final

theorem FitInput.constant_small [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v d.chart.D₀<1 := by
  let a := projected4 p
  let g := a.map i
  let n := d.μ^4*27/(d.z.a*d.z.b)
  have w : Slice.Fit v false d.f4 g n := h.fit4
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  have u := w.close _ 0 (map_one v).le z
  have t := w.close _ 0 (show v (-1)≤1 by rw [v.map_neg,map_one]) z
  have b := v.map_sub_lt u t
  rw [show n*d.f4.eval false 1 0 1-g.eval false 1 0 1-
      (n*d.f4.eval false (-1) 0 1-g.eval false (-1) 0 1)=
      2*(n*d.f4.linear-i a.linear) by
      simp [g,Slice.linear,Slice.map,Slice.eval]
      ring,map_mul,h.unit 2,one_mul] at b
  have y := Slice.lift_gap i h.hi h.hv 0 b (by
    rw [show ρ a.linear=(a.map ρ).linear by simp [Slice.linear,Slice.map],map_zero]
    unfold a
    rw [projected4_map,h.center]
    norm_num [Slice.linear,projected4,origin])
  have nm := h.src.nm
  have na := h.src.na
  have nb := h.src.nb
  rw [map_zero,sub_zero,show n*d.f4.linear= -27*d.chart.D₀ by
      rw [show d.f4.linear= -d.tc*d.k by rw [←h.src.k];simp [Slice.linear,Input.f4,poleSlice4]]
      unfold Input.tc Input.chart n
      field_simp,map_mul,v.map_neg,h.unit 27,one_mul] at y
  exact y

theorem FitInput.lift8 [CharZero K] (h : FitInput v i d p δ I J Q D E F)
    (ed : d.μ*d.z.d=1) :
    v (d.chart.c8+d.chart.a0)≤max (v d.chart.S) (max (v d.chart.Z) (v d.chart.e)) := by
  have na := h.src.na
  have nm := h.src.nm
  have u := (h.data.velocity h.ai ed).2.2.2.2
  have q := (Near.of_gap (Near.refl (h.unit 2).le).neg.le u).le
  have k : d.chart.c8+d.chart.a0=d.chart.S*(2*(d.μ*termM6 d.V)) := by
    simp only [Input.chart,Slice.contact,Input.f8,poleSlice8,Input.cc,termC6,Upper.c0]
    field_simp
    ring
  rw [k,map_mul,map_mul v 2,h.unit 2,one_mul]
  exact (mul_le_of_le_one_right zero_le q).trans (le_max_left _ _)

theorem FitInput.velocity [CharZero K] (h : FitInput v i d p δ I J Q D E F)
    (ed : d.μ*d.z.d=1) : v d.chart.y6≤1 ∧ v d.chart.y7≤1 := by
  obtain ⟨a,_,y,b,_⟩ := h.data.velocity h.ai ed
  have t := (Near.of_gap (Near.refl (h.unit 2).le).neg.le b).le
  change v (-(d.μ*d.z.a*d.V 6)/3)≤1 ∧ v (d.μ*(d.Y 30*d.V 6/4-d.V 4)/3)≤1
  constructor
  · rw [map_div₀,h.unit 3,div_one,v.map_neg];exact a.le
  rw [map_div₀,h.unit 3,div_one,mul_sub,←mul_div_assoc,←mul_assoc]
  apply v.map_sub_le _ t
  rw [map_div₀,h.unit 4,div_one]
  exact y.le

#print axioms FitInput.constant_small
#print axioms FitInput.lift8
#print axioms FitInput.velocity
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]
variable {Γ R : Type} [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R]
  {v : Valuation K Γ} {i : R→+*K} {d : Input K} {p : Point R}
  {δ I J : Γ} {Q D E F : ℕ→K}
local notation "ρ" => IsLocalRing.residue R


theorem reduce_scale {x y a : K} (u : v a=1) (eq : y=a*x) (hv : v y≤1) : v x≤1 := by
  rwa [eq,map_mul,u,one_mul] at hv

theorem FitInput.bounds [CharZero K] (h : FitInput v i d p δ I J Q D E F)
    (ed : d.μ*d.z.d=1) (hh : v d.h<1) (he : v d.δ<1) (ht : v d.chart.H<1)
    (zz : d.P 3-d.P 8*d.V 3=d.Z 0+d.P 11*d.V 0) : Bounds v d.chart := by
  obtain ⟨y6,y7⟩ := h.velocity ed
  refine ⟨h.data.scale.num,hh,he,h.src.nh,h.src.nd,ht,h.constant_small,?_,?_,?_,?_,y6,y7,
    h.k8 hh,h.k9 hh,h.k10 hh,h.c8,h.c9,h.c10,h.a0,h.a1,h.a2,?_,h.b0,h.b1,h.b2,?_,
    h.lift8 ed,h.lift10 zz⟩
  · exact reduce_scale (h.unit 27) (by unfold Input.chart;ring) h.fit4.base
  · exact reduce_scale (h.unit 3) (by unfold Input.chart;ring) (h.fit5.lower_bound (h.unit 2) hh.le)
  · exact reduce_scale (h.unit 3) (by unfold Input.chart;ring) (h.fit6.lower_bound (h.unit 2) hh.le)
  · exact reduce_scale (h.unit 18) (by unfold Input.chart;ring) (h.fit7.lower_bound (h.unit 2) hh.le)
  · change v ((-8)-(-8))<1
    rw [sub_self,map_zero]
    exact zero_lt_one
  rw [show d.chart.b3-80= -(d.chart.H/3) by unfold Input.chart;ring,
    v.map_neg,map_div₀,h.unit 3,div_one]
  exact ht

#print axioms reduce_scale
#print axioms FitInput.bounds
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDepthEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDepthEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDepthEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDepthEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDepthEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDepthEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDepthEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open SecondPole.DeepOctic
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
local notation "U₀" => (A₀/trueParam)
local notation "μ" => secondOriginalEvenRow.d⁻¹

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "ν" => secondV q
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "H₀" => secondFiniteActualH.snd

open SecondPole.Window

theorem DepthCalibration.bounds (b : DepthCalibration d)
    (ht : ν (Z).d^2<ν (Z).t) (hc : ν (Z).t^2<ν (Z).d*ν (Z).c) :
    DeepOctic.Bounds ν secondDepthInput.chart := by
  let u := secondDepthInput
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let V := vOf Y T
  let Q := Y/ₘT
  let M := wbar V (wOf Y T)
  let I := max (ν d.A) (ν trueParam)
  let J := max 1 (ν d.B)
  let Δ := Sector.speed (ν μ) (ν d.A)
  have h := b.valid
  have n := h.scale.nonzero
  have t : ι 1=μ^2*u.tc := by
    change ι 1=μ^2*(μ^2)⁻¹
    rw [map_one,mul_inv_cancel₀ (pow_ne_zero _ n)]
  have c : ι 1=μ^3*u.cc := by
    change ι 1=μ^3*(μ^3)⁻¹
    rw [map_one,mul_inv_cancel₀ (pow_ne_zero _ n)]
  have g := h.radius 1 1 t c
  obtain ⟨w,ew,ow⟩ := b.focus
  obtain ⟨chain,link,_⟩ := second_octic_mixed
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have a := Final.quotient_tail hy (sectionT_ok hy secondOriginalDualRow) hY hT
  obtain ⟨ab,k⟩ := h.data
  have fit : FitInput ν ι u w Δ I J (read Q) (read (shiftH0 Q V))
      (read (shiftH1 Q V M)) (read (shiftH2 Q V M)) := by
    refine ⟨b.source hc,primeToField_injective (secondIdeal q),second_scalar_local_iff q,
      ?_,?_,?_,?_,ew,ow,a,link,chain,k⟩
    · change Δ*I*J≤ν A₀*ν B₀
      rwa [b.a,b.b]
    · change ν A₀≤I
      rw [b.a]
      exact le_max_left _ _
    · change ν B₀≤J
      rw [b.b]
      exact le_max_right _ _
    change Sector.Radius ν μ (ν A₀) (ν B₀) secondUpperRaw u.tc u.cc (Z).s (Y₀).r
    rw [b.a,b.b]
    exact g
  have dp := zero_lt_one.trans h.scale.peak.1
  have tp := (pow_pos dp 2).trans ht
  apply fit.bounds (inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1) _ _ _
    second_deep_heads.2.2
  · change ν ((Z).d^2/(Z).t)<1
    rw [map_div₀,map_pow,div_lt_one₀ tp]
    exact ht
  · change ν ((Z).t^2/((Z).d*(Z).c))<1
    rw [map_div₀,map_pow,map_mul,div_lt_one₀ ((pow_pos tp 2).trans hc)]
    exact hc
  change ν (H₀/(A₀*B₀))<1
  rw [map_div₀,div_lt_one₀ ((ν).pos_iff.mpr (mul_ne_zero b.nzA b.nzB)),b.mixed]
  exact b.high

/-- The odd residue hypothesis enters only through the label gap.
All divisions and all limiting estimates are over the given place. -/
theorem second_no_deep_point (o : Odd (secondInertia q)) : ¬secondDeepPoint q := by
  rintro ⟨ht,hc,d,h,k⟩
  have f := h.calibrate k
  exact DeepOctic.impossible (f.source hc).rows (f.bounds ht hc) (f.gap o)

#print axioms DepthCalibration.bounds
#print axioms second_no_deep_point

end
end MultiplicationBudget.BReflection.Semilinear
