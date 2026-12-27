import SecondPoleLinkPeakExtraOcticFactorsM
import SecondPoleLinkPeakEightDepthActual
import SecondPoleLinkPeakEightDepthHeads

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


def SecondPole.DeepOctic.origin {R : Type} [CommRing R] : Sector.Point R :=
  ⟨1,1,0,0,0,0,1,1,-120,0,0,0,0,1⟩

theorem DispRed.lift {x : PencilSource} {t : secondK q} (h : DispRed q x t) :
    ∃ a : secondDVR q, ι a=x ∧ ρ a=t := by
  obtain ⟨a,e⟩ := (second_scalar_local_iff q _).mpr h.bound
  change ι a=x at e
  exact ⟨a,e,(DispRed.fromDVR (q:=q) e).eq h rfl⟩

theorem DepthCalibration.focus (h : DepthCalibration d) :
    ∃ w : Sector.Point (secondDVR q),
      Sector.Point.map ι w=Sector.sample secondUpperRaw μ secondDepthInput.tc secondDepthInput.cc
        (Z).s (Y₀).r A₀ B₀ ∧ Sector.Point.map ρ w=DeepOctic.origin := by
  have k := h.valid
  obtain ⟨_,_,f0,g0,s0,r0,l0,p0,q0,_,e0⟩ := h.face
  have sa {i : Fin 4} (z : d.even i=0) : ν (secondOcticFirst μ μ i/A₀)<1 := by
    have x := depth_small (q:=q) (a:=d.a i) z
    rw [k.upper,map_div₀] at x
    rwa [map_div₀,h.a]
  have sb {i : Fin 7} (z : d.odd i=0) : ν (secondOcticOther μ μ d.A i/B₀)<1 := by
    have x := depth_small (q:=q) (a:=d.b i) z
    rw [k.lower,map_div₀] at x
    rwa [map_div₀,h.b]
  obtain ⟨f,hf,yf⟩ := (DispRed.small (q:=q) (sa f0)).lift
  obtain ⟨g,hg,yg⟩ := (DispRed.small (q:=q) (sb g0)).lift
  obtain ⟨s,hs,ys⟩ := (DispRed.small (q:=q) (sa s0)).lift
  obtain ⟨r,hr,yr⟩ := (DispRed.small (q:=q) (sb r0)).lift
  obtain ⟨l,hl,yl⟩ := (DispRed.small (q:=q) (sa l0)).lift
  obtain ⟨q',hq,yq⟩ := (DispRed.small (q:=q) (sb q0)).lift
  have sp : ν (μ*(-secondTrueY 29/8)*A₀^2/B₀)<1 := by
    have u : ν (μ*(-secondTrueY 29/8)*d.A^2/B₀)<1 := sb p0
    rw [map_div₀,map_mul,map_pow] at u ⊢
    rwa [h.a]
  have se : ν (μ*(3*secondUpperRaw.e)/(A₀*B₀))<1 := by
    have u : ν (μ*((Z).x*H₀)/d.A/B₀)<1 := sb e0
    rw [show μ*((Z).x*H₀)/d.A/B₀=μ*((Z).x*H₀)/(d.A*B₀) by ring,map_div₀,map_mul ν d.A] at u
    rwa [←second_upper_eta,map_div₀,map_mul ν A₀,h.a]
  obtain ⟨p,hp,yp⟩ := (DispRed.small (q:=q) sp).lift
  obtain ⟨e,he,ye⟩ := (DispRed.small (q:=q) se).lift
  have na := h.nzA
  have nb := h.nzB
  have mh : DispRed q (H₀/(A₀*B₀)) 0 := DispRed.small (by
    rw [map_div₀,div_lt_one₀ ((ν).pos_iff.mpr (mul_ne_zero na nb)),h.mixed]
    exact h.high)
  have mn : DispRed q (trueParam*secondN/(A₀*B₀)) (-120) :=
    (mh.sub (DispRed.digit q 120)).via (by rw [second_normal_top];field_simp;ring) (zero_sub _)
  obtain ⟨n,hn,yn⟩ := mn.lift
  refine ⟨⟨1,1,f,g,s,r,1,1,n,e,p,q',l,1⟩,?_,?_⟩
  · simp only [Sector.Point.map,Sector.sample,map_one,hf,hg,hs,hr,hn,he,hp,hq,hl]
    change _=Sector.Point.mk (A₀/A₀) (B₀/B₀) _ _ (μ^2*(Z).s/A₀) (μ^2*(Y₀).r/B₀)
      (μ^2*(μ^2)⁻¹) (μ^3*(μ^3)⁻¹) _ _ _ _ _ (μ*(Z).d)
    rw [div_self na,div_self nb,mul_inv_cancel₀ (pow_ne_zero _ k.scale.nonzero),
      mul_inv_cancel₀ (pow_ne_zero _ k.scale.nonzero),inv_mul_cancel₀ (OcticScale.pole k.scale.peak).1,sq μ]
    rfl
  simp only [Sector.Point.map,DeepOctic.origin,map_one,yf,yg,ys,yr,yn,ye,yp,yq,yl]

#print axioms SecondPole.DeepOctic.origin
#print axioms DispRed.lift
#print axioms DepthCalibration.focus

end
end MultiplicationBudget.BReflection.Semilinear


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


structure FitInput (v : Valuation K Γ) (i : R→+*K) (d : Input K)
    (p : Point R) (δ I J : Γ) (Q D E F : ℕ→K) : Prop where
  src : Source d
  hi : Function.Injective i
  hv : ∀ z, (∃ a, i a=z) ↔ v z≤1
  ab : δ*I*J≤v d.z.a*v d.z.b
  ai : v d.z.a≤I
  bj : v d.z.b≤J
  radius : Radius v d.μ (v d.z.a) (v d.z.b) d.z d.tc d.cc d.s d.r
  image : Point.map i p=sample d.z d.μ d.tc d.cc d.s d.r d.z.a d.z.b
  center : Point.map ρ p=origin
  tail : Final.Tail d.T d.V d.P Q
  link : Front.Relation d.Y d.T Q d.O
  chain : Chain d.V d.W Q D E F d.Z
  data : Data v d.μ δ I J d.z d.Y d.T d.V d.W d.P d.L

theorem FitInput.move (h : FitInput v i d p δ I J Q D E F)
    {a b : K} (ha : v a≤1) (hb : v b≤1) :
    Radius v d.μ (v d.z.a) (v d.z.b) d.z (a*d.tc) (b*d.cc) (1*d.s) (1*d.r) := by
  have u := h.radius
  rw [one_mul,one_mul]
  refine ⟨u.cond,u.num,u.label,u.a,u.b,u.f,u.g,u.s,u.r,u.e,u.d,?_,?_⟩
  · rw [mul_left_comm _ a,map_mul]
    exact (mul_le_of_le_one_left zero_le ha).trans u.t
  rw [mul_left_comm _ b,map_mul]
  exact (mul_le_of_le_one_left zero_le hb).trans u.c

theorem FitInput.model (h : FitInput v i d p δ I J Q D E F) (g : Slice R) (k : Bool) :
    ∀ t c, v t≤1 → v c≤1 → v ((g.map i).eval k t c 1)≤1 := by
  intro t c ht hc
  obtain ⟨a,rfl⟩ := (h.hv _).mpr ht
  obtain ⟨b,rfl⟩ := (h.hv _).mpr hc
  apply (h.hv _).mp
  exact ⟨g.eval k a b 1,by rw [Slice.map_eval,map_one]⟩

#print axioms FitInput
#print axioms FitInput.move
#print axioms FitInput.model

theorem FitInput.fit4 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v false d.f4 ((projected4 p).map i) (d.μ^4*27/(d.z.a*d.z.b)) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f4,projected4_map,h.image,projected4_eval,disturb_sample,
    poleSlice4_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe4 h.src.na h.src.nb u h.ab h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit4

theorem FitInput.fit5 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v false d.f5 ((projected5 p).map i) (d.μ^5*3/d.z.a) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f5,projected5_map,h.image,projected5_eval,disturb_sample,
    poleSlice5_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe5 h.src.na h.src.nb u h.ab h.bj h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit5

theorem FitInput.fit6 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v false d.f6 ((projected6 p).map i) (d.μ^5*3/d.z.b) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f6,projected6_map,h.image,projected6_eval,disturb_sample,
    poleSlice6_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe6 h.src.na h.src.nb u h.ab h.ai h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit6

theorem FitInput.fit7 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v false d.f7 ((projected7 p).map i) (d.μ^5*18/(d.z.a*d.z.b)) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f7,projected7_map,h.image,projected7_eval,disturb_sample,
    poleSlice7_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe7 h.src.na h.src.nb u h.ab h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit7

theorem FitInput.fit8 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v true d.f8 ((projected8 p).map i) (d.μ^6*3/d.z.a) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f8,projected8_map,h.image,projected8_eval,disturb_sample,
    poleSlice8_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe8 h.src.na h.src.nb u h.ab h.bj h.tail h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit8

theorem FitInput.fit9 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v true d.f9 ((projected9 p).map i) (d.μ^6*9/d.z.b) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f9,projected9_map,h.image,projected9_eval,disturb_sample,
    poleSlice9_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe9 h.src.na h.src.nb u h.ab h.ai h.tail h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit9

theorem FitInput.fit10 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    Slice.Fit v true d.f10 ((projected10 p).map i) (d.μ^6*6/(d.z.a*d.z.b)) := by
  refine ⟨?_,h.model _ _⟩
  intro a b ha hb
  rw [Input.f10,projected10_map,h.image,projected10_eval,disturb_sample,
    poleSlice10_eval,div_mul_eq_mul_div,mul_assoc]
  have u := h.move ha hb
  exact observe10 h.src.na h.src.nb u h.ab h.tail h.link h.data (u.band h.data.scale h.ai h.bj)

#print axioms FitInput.fit10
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


theorem smaller {x y a b n : K} (u : v n=1)
    (e : a=n*x) (f : b=n*y) (k : v (a-b)<1) : v (x-y)<1 := by
  rwa [e,f,←mul_sub,map_mul,u,one_mul] at k

theorem FitInput.unit (h : FitInput v i d p δ I J Q D E F)
    (n : ℕ) [n.AtLeastTwo] : v (OfNat.ofNat n : K)=1 := by
  have a : 1<n := Nat.AtLeastTwo.one_lt
  exact h.data.scale.num n (by omega)

#print axioms smaller
#print axioms FitInput.unit

theorem FitInput.k8 [CharZero K] (h : FitInput v i d p δ I J Q D E F) (hh : v d.h<1) :
    v (d.chart.k8-(-8))<1 := by
  obtain ⟨a,ea⟩ := (h.hv _).mpr hh.le
  have ha : ρ a=0 := strict_zero v i h.hi h.hv _ (by rwa [ea])
  have z := h.fit8.upper_limit i h.hi h.hv h.data.scale.num a (-24:R) ha (by
    rw [projected8_map,h.center]
    norm_num [projected8,origin,map_ofNat])
  rw [ea,map_neg,map_ofNat] at z
  exact smaller (h.unit 3) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.k8

theorem FitInput.k9 [CharZero K] (h : FitInput v i d p δ I J Q D E F) (hh : v d.h<1) :
    v (d.chart.k9-(-8))<1 := by
  obtain ⟨a,ea⟩ := (h.hv _).mpr hh.le
  have ha : ρ a=0 := strict_zero v i h.hi h.hv _ (by rwa [ea])
  have z := h.fit9.upper_limit i h.hi h.hv h.data.scale.num a (-72:R) ha (by
    rw [projected9_map,h.center]
    norm_num [projected9,origin,map_ofNat])
  rw [ea,map_neg,map_ofNat] at z
  exact smaller (h.unit 9) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.k9

theorem FitInput.k10 [CharZero K] (h : FitInput v i d p δ I J Q D E F) (hh : v d.h<1) :
    v (d.chart.k10-(-48))<1 := by
  obtain ⟨a,ea⟩ := (h.hv _).mpr hh.le
  have ha : ρ a=0 := strict_zero v i h.hi h.hv _ (by rwa [ea])
  have z := h.fit10.upper_limit i h.hi h.hv h.data.scale.num a (-288:R) ha (by
    rw [projected10_map,h.center]
    norm_num [projected10,origin,map_ofNat])
  rw [ea,map_neg,map_ofNat] at z
  exact smaller (h.unit 6) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.k10

theorem FitInput.c8 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.c8-(40))<1 := by
  have z := h.fit8.contact_limit i h.hi h.hv (120:R) (by
    rw [projected8_map,h.center]
    norm_num [Slice.contact,projected8,origin,map_ofNat])
  rw [map_ofNat] at z
  exact smaller (h.unit 3) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.c8

theorem FitInput.c9 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.c9-(40))<1 := by
  have z := h.fit9.contact_limit i h.hi h.hv (360:R) (by
    rw [projected9_map,h.center]
    norm_num [Slice.contact,projected9,origin,map_ofNat])
  rw [map_ofNat] at z
  exact smaller (h.unit 9) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.c9

theorem FitInput.c10 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.c10-(-400))<1 := by
  have z := h.fit10.contact_limit i h.hi h.hv (-2400:R) (by
    rw [projected10_map,h.center]
    norm_num [Slice.contact,projected10,origin,map_ofNat])
  rw [map_neg,map_ofNat] at z
  exact smaller (h.unit 6) (by unfold Input.chart;ring) (by norm_num) z

#print axioms FitInput.c10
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


theorem FitInput.vanish (h : FitInput v i d p δ I J Q D E F) (a : R) (e : ρ a=0) : v (i a)<1 := by
  apply lt_of_le_of_ne ((h.hv _).mp ⟨_,rfl⟩)
  intro y
  exact ((residue_unit v i h.hi h.hv a).mpr y) e

theorem FitInput.shiftS (h : FitInput v i d p δ I J Q D E F) : v d.chart.S<1 := by
  have u : i p.s=d.chart.S := congrArg Point.s h.image
  rw [←u]
  exact h.vanish p.s (congrArg Point.s h.center)

theorem FitInput.shiftR (h : FitInput v i d p δ I J Q D E F) : v d.chart.Z<1 := by
  have u : i p.r=d.chart.Z := congrArg Point.r h.image
  rw [←u]
  exact h.vanish p.r (congrArg Point.r h.center)

#print axioms FitInput.vanish
#print axioms FitInput.shiftS
#print axioms FitInput.shiftR

theorem FitInput.a0 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.a0-(-40))<1 := by
  have j := estimateA0 h.src.na h.src.nb h.data h.radius h.ab h.bj
  rw [←h.image,←mapA0] at j
  have y := Slice.lift_gap i h.hi h.hv (-120:R) j (by
    rw [mapA0,h.center]
    norm_num [valueA0,origin,map_ofNat])
  rw [map_neg,map_ofNat] at y
  have e : v (d.chart.a0-(-40))<1 :=
    smaller (h.unit 3) (by unfold Input.chart;ring) (by norm_num) y
  exact e

#print axioms FitInput.a0

theorem FitInput.a1 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.a1-(-60))<1 := by
  have j := estimateA1 h.src.na h.src.nb h.data h.radius h.ab h.bj
  rw [←h.image,←mapA1] at j
  have y := Slice.lift_gap i h.hi h.hv (-180:R) j (by
    rw [mapA1,h.center]
    norm_num [valueA1,origin,map_ofNat])
  rw [map_neg,map_ofNat] at y
  have e : v (d.μ^2*Upper.c1 d.V d.W d.L/d.z.a-(-60))<1 :=
    smaller (h.unit 3) (by ring) (by norm_num) y
  have u := v.map_sub_lt e h.shiftS
  rw [show d.chart.a1-(-60)=d.μ^2*Upper.c1 d.V d.W d.L/d.z.a-(-60)-d.chart.S by
    unfold Input.chart;ring]
  exact u

#print axioms FitInput.a1

theorem FitInput.a2 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.a2-(-40))<1 := by
  have j := estimateA2 h.src.na h.src.nb h.data h.radius h.ab h.bj
  rw [←h.image,←mapA2,pow_one] at j
  have y := Slice.lift_gap i h.hi h.hv (-120:R) j (by
    rw [mapA2,h.center]
    norm_num [valueA2,origin,map_ofNat])
  rw [map_neg,map_ofNat] at y
  have e : v (d.chart.a2-(-40))<1 :=
    smaller (h.unit 3) (by unfold Input.chart;ring) (by norm_num) y
  exact e

#print axioms FitInput.a2

theorem FitInput.b0 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.b0-(400))<1 := by
  have j := estimateM0 h.src.na h.src.nb h.chain h.link h.data h.radius h.ab
  rw [←h.image,←mapM0] at j
  have y := Slice.lift_gap i h.hi h.hv (9600:R) j (by
    rw [mapM0,h.center]
    norm_num [valueM0,origin,map_ofNat])
  rw [map_ofNat] at y
  have e : v (d.chart.b0-(400))<1 :=
    smaller (h.unit 24) (by unfold Input.chart;unfold Input.m0;ring) (by norm_num) y
  exact e

#print axioms FitInput.b0

theorem FitInput.b1 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.b1-(600))<1 := by
  have j := estimateM1 h.src.na h.src.nb h.chain h.link h.data h.radius h.ab
  rw [←h.image,←mapM1] at j
  have y := Slice.lift_gap i h.hi h.hv (14400:R) j (by
    rw [mapM1,h.center]
    norm_num [valueM1,origin,map_ofNat])
  rw [map_ofNat] at y
  have e : v (d.μ^2*d.m1/(8*d.z.a*d.z.b)-(600))<1 :=
    smaller (h.unit 24) (by unfold Input.m1;ring) (by norm_num) y
  have u := v.map_add_lt h.shiftS h.shiftR
  have t : v (5*(d.chart.S+d.chart.Z))<1 := by rw [map_mul,h.unit 5,one_mul];exact u
  rw [show d.chart.b1-600=d.μ^2*d.m1/(8*d.z.a*d.z.b)-600+5*(d.chart.S+d.chart.Z) by
    have na := h.src.na
    have nb := h.src.nb
    unfold Input.chart
    field_simp
    ring]
  exact v.map_add_lt e t

#print axioms FitInput.b1

theorem FitInput.b2 [CharZero K] (h : FitInput v i d p δ I J Q D E F) :
    v (d.chart.b2-(400))<1 := by
  have j := estimateM2 h.src.na h.src.nb h.chain h.link h.data h.radius h.ab
  rw [←h.image,←mapM2,pow_one] at j
  have y := Slice.lift_gap i h.hi h.hv (9600:R) j (by
    rw [mapM2,h.center]
    norm_num [valueM2,origin,map_ofNat])
  rw [map_ofNat] at y
  have e : v (d.chart.b2-(400))<1 :=
    smaller (h.unit 24) (by unfold Input.chart;unfold Input.m2;ring) (by norm_num) y
  exact e

#print axioms FitInput.b2
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
