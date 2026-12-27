import SecondPoleLinkPeakEightCapture
import SecondPoleLinkPeakExtraOcticMix
import SecondPoleLinkPeakUpperSecond
import SecondPoleLinkPeakLowerPair
import SecondPoleLinkFarInput
import SecondPoleLinkPeakEightAxes
import SecondPoleLinkPeakExtraAlphaPoint

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {S : K≃+*K}


theorem far_entry (V W R : (DualNumber K)[X]) {a b : K}
    (h1 : (top30 V W).fst=a) (h2 : (top30 V W).snd=0)
    (h3 : (top29 V W).fst=0) (h4 : (top29 V W).snd=b) :
    (farCoeff V W R).snd=8*read R 3-a*read R 5-b*read R 6 := by
  change 8*(R.coeff 3).snd+0*(R.coeff 3).fst-
    ((top30 V W).fst*(R.coeff 5).snd+(top30 V W).snd*(R.coeff 5).fst)-
    ((top29 V W).fst*(R.coeff 6).snd+(top29 V W).snd*(R.coeff 6).fst)=
    8*(R.coeff 3).snd-a*(R.coeff 5).snd-b*(R.coeff 6).fst
  rw [h1,h2,h3,h4]
  ring

#print axioms far_entry
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightMixed1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMixed2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMixed3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightMixed4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightMixed5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightMixed6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightMixed7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightMixed8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightMixed9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open SecondPole.Window

theorem second_octic_mixed :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let Q := Y/ₘT
    let U := wbar V W
    let R₀ := shiftR0 Q V
    let R₁ := shiftR1 Q V U
    let R₂ := shiftR2 Q V U
    let Z := Sector.slots (read R₀ 3) (read R₁ 3) (read R₂ 3)
    let c₀ := 8*Z 0-read Y 30*Upper.d0 (read V) (read P)-read Y 29*Upper.c0 (read V) (read P)
    let c₁ := 8*Z 1-read Y 30*Upper.d1 (read V) (read W) (read P) (read L)-
      read Y 29*Upper.c1 (read V) (read W) (read L)
    let c₂ := 8*Z 2-read Y 30*Upper.d2 (read V) (read W) (read L)-
      read Y 29*Upper.c2 (read V) (read W) (read L)
    let z := secondOriginalEvenRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let u := secondOriginalOddRow
    let x := z.x
    let H := secondFiniteActualH.snd
    let J := secondFiniteActualH1.snd
    Sector.Chain (read V) (read W) (read Q) (read (shiftH0 Q V))
      (read (shiftH1 Q V U)) (read (shiftH2 Q V U)) Z ∧
      Front.Relation (read Y) (read T) (read Q) (read (Y%ₘT)) ∧
      3*c₀+3*c₁*x+3*c₂*x^2+(1920*a*b-8*H)*x^3+
        (24*J+72*(a*u.g+b*z.f)-12*(x*H))*z.u-x*(-120*(a*u.r+b*z.s))=0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let G := secondDualGrade (fractionSign P31)
  let Q := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 Q V
  let R₁ := shiftR1 Q V U
  let R₂ := shiftR2 Q V U
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,_,hW,_⟩ := finite_high_graded_div G hy ht.cent hY hT
  have hQ : Centered Q 20 := div_centered hy ht.cent (by decide) (by decide)
  have Hq : G.Good Q := (G.good_div_mod Y T hY hT ht.cent.monic (by rw [ht.cent.degree])).1
  have c := Sector.cubic_capture hQ (v_top hy ht.cent) Hq hV hW
  obtain ⟨v0,u0,v1,u1⟩ := Upper.residual_pair hy ht hY hT
  obtain ⟨v2,u2⟩ := Upper.second_pair hy ht hY hT
  obtain ⟨hA',hB',hA₀,hB₀,hξ,hJ',_,ys,y30,t30,t29,y29,_⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  have h30 : read Y 30=secondOriginalTargetLabels 30 := by
    rw [SecondPole.Window.read,show Y.coeff 30=secondDualTargetLabels secondOriginalTargetLabels 30 from ys 30]
    rfl
  have h29 : read Y 29=secondOriginalTargetLabels 29 := by
    rw [SecondPole.Window.read,show Y.coeff 29=secondDualTargetLabels secondOriginalTargetLabels 29 from ys 29]
    rfl
  have entry (R : (DualNumber PencilSource)[X]) :
      (farCoeff V W R).snd=8*read R 3-read Y 30*read R 5-read Y 29*read R 6 :=
    Sector.far_entry V W R (y30.trans h30.symm) t30 t29 (y29.trans h29.symm)
  have hh : 3*(hOf Y T).snd=secondFiniteActualH.snd := by
    have a : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    have b := congrArg TrivSqZeroExt.snd a
    change 3*(hOf Y T).snd+0*(hOf Y T).fst=secondFiniteActualH.snd at b
    rwa [zero_mul,add_zero] at b
  have h6 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have h5 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have h3 : (secS Y w).coeff 3=0 := congrFun secondOriginalDual_rows_zero (3:Fin 11)
  have eq := far_scalar w.x w.u (farCoeff V W R₀) (farCoeff V W R₁) (farCoeff V W R₂)
    (2*W.coeff 2-V.coeff 6) (2*W.coeff 1-V.coeff 5) w.f w.g w.s w.r
    (tenJ W P L) (P.coeff 11) (hOf Y T)
    actualSecondShiftedA secondFiniteShiftedB secondFiniteActualH.snd secondFiniteActualH1.snd
    secondFiniteActualX_snd_zero secondFiniteActualU_snd_zero hA₀ hB₀ hA' hB' hJ' hh hξ
    (far_cubic hy w h6 h5 h3)
  rw [entry R₀,entry R₁,entry R₂,u0,v0,u1,v1,u2,v2] at eq
  exact ⟨c,Front.relation hy ht hY hT,eq⟩

#print axioms second_octic_mixed

theorem OcticFrame.Valid.mixed_row {q : SecondActualPrime} {μ σ : PencilSource}
    {frame : OcticFrame q} (h : frame.Valid μ σ) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let x := z.x
    let H := secondFiniteActualH.snd
    let J := secondFiniteActualH1.snd
    let M := v frame.A*v frame.B
    ∃ c₀ c₁ c₂ : PencilSource,
      v (μ^3*c₀)≤M ∧ v (μ^2*c₁)≤M ∧ v (μ*c₂)≤M ∧
      c₀+c₁*x+c₂*x^2+(1920*a*b-8*H)*x^3+
        (24*J+72*(a*u.g+b*z.f)-12*(x*H))*z.u-x*(-120*(a*u.r+b*z.s))=0 := by
  let v := secondV q
  obtain ⟨c,r,eq⟩ := second_octic_mixed
  obtain ⟨ab,hts⟩ := h.data
  obtain ⟨c0,c1,c2⟩ := c.mix r hts ab h.param
    (h.boundA 0) (h.boundB 0) (h.boundA 1) (h.boundB 1)
  have k : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  refine ⟨_,_,_,?_,?_,?_,eq⟩
  · rw [mul_left_comm,map_mul,k,one_mul]
    exact c0
  · rw [mul_left_comm,map_mul,k,one_mul]
    exact c1
  rw [mul_left_comm,map_mul,k,one_mul]
  exact c2

#print axioms OcticFrame.Valid.mixed_row

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {S : K≃+*K}

variable {R Γ : Type} [CommRing R] [IsLocalRing R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem projective (x : K) :
    ∃ (U V : R), i U=i V*x ∧ (V=1 ∨ (U=1 ∧ ρ V=0)) := by
  rcases le_or_gt (v x) 1 with l|l
  · obtain ⟨U,u⟩ := (hv _).mpr l
    exact ⟨U,1,by rw [u,map_one,one_mul],Or.inl rfl⟩
  have e : v x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ l
  obtain ⟨V,z⟩ := (hv _).mpr e.le
  have n := v.pos_iff.mp (zero_lt_one.trans l)
  exact ⟨1,V,by rw [map_one,z,inv_mul_cancel₀ n],Or.inr ⟨rfl,
    strict_zero v i hi hv V (by rw [z];exact e)⟩⟩

include hi hv in
theorem boundary (μ x u A c₀ c₁ c₂ a f s : K) (U V a' f' s' : R)
    (na : A≠0) (hx : 1<v (μ*x))
    (e0 : v (μ^3*c₀)≤v A) (e1 : v (μ^2*c₁)≤v A) (e2 : v (μ*c₂)≤v A)
    (hu : i U=i V*(u/(μ*x^3)))
    (ha : i a'=a/A) (hf : i f'=μ*f/A) (hs : i s'=μ^2*s/A)
    (row : c₀+x*c₁+x^2*c₂+x^3*a+f*u-x*s=0) :
    ρ V*ρ a'+ρ U*ρ f'=0 := by
  have p := pos_of_ne_zero ((_root_.map_ne_zero v).mpr na)
  have iz : v (μ*x)⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨nm,nx⟩ := mul_ne_zero_iff.mp (v.pos_iff.mp (zero_lt_one.trans hx))
  obtain ⟨Z,hZ⟩ := (hv _).mpr iz.le
  have z : ρ Z=0 := strict_zero v i hi hv Z (by rw [hZ];exact iz)
  have get (t : K) (k : v t≤v A) : ∃ y, i y=t/A :=
    (hv _).mpr (by rw [map_div₀];exact (div_le_one₀ p).mpr k)
  obtain ⟨R₀,h0⟩ := get _ e0
  obtain ⟨R₁,h1⟩ := get _ e1
  obtain ⟨R₂,h2⟩ := get _ e2
  have b : V*(Z^3*R₀+Z^2*(R₁-s')+Z*R₂+a')+U*f'=0 := by
    apply hi
    simp only [map_zero,map_add,map_pow,map_sub,map_mul,hZ,h0,h1,h2,ha,hf,hs,hu]
    linear_combination (norm := (field_simp;ring)) (i V/(A*x^3))*row
  have h := congrArg ρ b
  simpa [z] using h

#print axioms projective
#print axioms boundary
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightBoundary1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightBoundary2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightBoundary3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightBoundary4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightBoundary5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightBoundary6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightBoundary7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightBoundary8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightBoundary9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ : PencilSource} {frame : OcticFrame q}

def secondOcticRatio (μ : PencilSource) :=
  secondOriginalEvenRow.u/(μ*secondOriginalEvenRow.x^3)

theorem OcticFrame.Valid.pure_boundary (h : frame.Valid μ μ)
    (hx : 1<secondV q (μ*secondOriginalEvenRow.x))
    (U V : secondDVR q) (e : primeToField (secondIdeal q) U=primeToField (secondIdeal q) V*secondOcticRatio μ) :
    let r := IsLocalRing.residue (secondDVR q)
    r V*(-8*frame.even 0)+r U*frame.even 1=0 ∧
    r V*(-8*frame.odd 0)+r U*frame.odd 1=0 := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let z := secondOriginalEvenRow
  let t := secondOriginalOddRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨v0,v1,v2,u0,u1,u2⟩ := h.box
  obtain ⟨fa,fb⟩ := second_upper_original
  have a : i (frame.a 0)=actualSecondShiftedA/frame.A := h.upper 0
  have b : i (frame.b 0)=secondFiniteShiftedB/frame.B := h.lower 0
  have k : i (-8*frame.a 0)= -8*actualSecondShiftedA/frame.A := by
    rw [map_mul,map_neg,map_ofNat,a,←mul_div_assoc]
  have l : i (-8*frame.b 0)= -8*secondFiniteShiftedB/frame.B := by
    rw [map_mul,map_neg,map_ofNat,b,←mul_div_assoc]
  have s : i (frame.a 2)=μ^2*z.s/frame.A := by rw [sq];exact h.upper 2
  have t' : i (frame.b 2)=μ^2*t.r/frame.B := by rw [sq];exact h.lower 2
  have p := Sector.boundary v i hi hv μ z.x z.u frame.A _ _ _ _ z.f z.s U V
    _ (frame.a 1) _ h.na hx v0 v1 v2 e k (h.upper 1) s fa
  have d := Sector.boundary v i hi hv μ z.x z.u frame.B _ _ _ _ t.g t.r U V
    _ (frame.b 1) _ h.nb hx u0 u1 u2 e l (h.lower 1) t' fb
  rw [map_mul,map_neg,map_ofNat] at p d
  exact ⟨p,d⟩

#print axioms secondOcticRatio
#print axioms OcticFrame.Valid.pure_boundary

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightProject1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightProject2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightProject3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightProject4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightProject5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightProject6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightProject7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightProject8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightProject9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ : PencilSource} {d : OcticFrame q}

def OcticFrame.linkA (d : OcticFrame q) := 1920*d.a 0*d.b 0-8*d.topH

def OcticFrame.linkF (d : OcticFrame q) (J : secondDVR q) :=
  24*(J-d.topH)+72*(d.a 0*d.b 1+d.b 0*d.a 1)-12*d.b 6

def OcticFrame.linkS (d : OcticFrame q) := -120*(d.a 0*d.b 2+d.b 0*d.a 2)

theorem OcticFrame.Valid.links (h : d.Valid μ μ) (e : μ*secondOriginalEvenRow.d=1)
    (J : secondDVR q) (j : primeToField (secondIdeal q) J=μ*secondOcticSlope/(d.A*d.B)) :
    let i := primeToField (secondIdeal q)
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let z := secondOriginalEvenRow
    let t := secondOriginalOddRow
    let H := secondFiniteActualH.snd
    i d.linkA=(1920*a*b-8*H)/(d.A*d.B) ∧
    i (d.linkF J)=μ*(24*secondFiniteActualH1.snd+72*(a*t.g+b*z.f)-12*(z.x*H))/(d.A*d.B) ∧
    i d.linkS=μ^2*(-120*(a*t.r+b*z.s))/(d.A*d.B) := by
  let i := primeToField (secondIdeal q)
  let z := secondOriginalEvenRow
  let t := secondOriginalOddRow
  have a : i (d.a 0)=actualSecondShiftedA/d.A := h.upper 0
  have b : i (d.b 0)=secondFiniteShiftedB/d.B := h.lower 0
  have f : i (d.a 1)=μ*z.f/d.A := h.upper 1
  have g : i (d.b 1)=μ*t.g/d.B := h.lower 1
  have s : i (d.a 2)=μ*μ*z.s/d.A := h.upper 2
  have r : i (d.b 2)=μ*μ*t.r/d.B := h.lower 2
  obtain ⟨top,_,η⟩ := h.recover
  have l : i (J-d.topH)=μ*secondFiniteActualH1.snd/(d.A*d.B) := by
    rw [map_sub,j,top,secondOcticSlope,mul_add,←mul_assoc μ secondOriginalEvenRow.d,
      e,one_mul,add_div,add_sub_cancel_right]
  have na := h.na
  have nb := h.nb
  dsimp only [i] at a b s r
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [OcticFrame.linkA,map_sub,map_mul,map_ofNat,a,b,top]
    field_simp
  · rw [OcticFrame.linkF,map_sub,map_add,map_mul,map_mul,map_add,map_mul,map_mul,map_mul,
      map_ofNat,map_ofNat,map_ofNat,a,b,f,g,l,η]
    field_simp
    ring
  simp only [OcticFrame.linkS,map_mul,map_neg,map_add,map_ofNat,a,b,s,r]
  field_simp
  ring

theorem OcticFrame.Valid.mixed_boundary (h : d.Valid μ μ) (e : μ*secondOriginalEvenRow.d=1)
    (hx : 1<secondV q (μ*secondOriginalEvenRow.x))
    (U V J : secondDVR q)
    (k : primeToField (secondIdeal q) U=primeToField (secondIdeal q) V*secondOcticRatio μ)
    (j : primeToField (secondIdeal q) J=μ*secondOcticSlope/(d.A*d.B)) :
    let r := IsLocalRing.residue (secondDVR q)
    r V*r d.linkA+r U*r (d.linkF J)=0 := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let z := secondOriginalEvenRow
  let t := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨c,l,m,c0,c1,c2,row⟩ := h.mixed_row
  rw [←map_mul v d.A d.B] at c0 c1 c2
  obtain ⟨g,p,r⟩ := h.links e J j
  refine Sector.boundary v i hi hv μ z.x z.u (d.A*d.B) c l m _
    (24*secondFiniteActualH1.snd+72*(a*t.g+b*z.f)-12*(z.x*secondFiniteActualH.snd))
    (-120*(a*t.r+b*z.s)) U V d.linkA (d.linkF J) d.linkS (mul_ne_zero h.na h.nb) hx
    c0 c1 c2 k g p r ?_
  linear_combination row

#print axioms OcticFrame.linkA
#print axioms OcticFrame.linkF
#print axioms OcticFrame.linkS
#print axioms OcticFrame.Valid.links
#print axioms OcticFrame.Valid.mixed_boundary

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {S : K≃+*K}

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

theorem alpha_projective [CharZero K] {a b f g n T U V : K}
    (unit : V=1 ∨ U=1 ∧ V=0)
    (e : V*(-8*a)+U*f=0) (k : V*(-8*b)+U*g=0)
    (m : V*(1920*a*b-8*H a b n)+U*(24*(-T-H a b n)+72*(a*g+b*f)-12*(-6*T))=0)
    (h : H a b n=0) :
    (∃ v : K, -8*a+v*f=0 ∧ -8*b+v*g=0 ∧
      40*a*b-n/3+v*(2*T+3*(a*g+b*f))=0) ∨
      (f=0 ∧ g=0 ∧ 2*T+3*(a*g+b*f)=0) := by
  rcases unit with y|⟨y,z⟩
  · subst V
    rw [one_mul] at e k
    refine Or.inl ⟨U,e,k,?_⟩
    unfold H at h m
    linear_combination m/24+U*h
  subst U V
  rw [zero_mul,zero_add,one_mul] at e k m
  exact Or.inr ⟨e,k,by linear_combination m/24+h⟩

#print axioms alpha_projective
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightAlpha1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAlpha2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAlpha3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightAlpha4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightAlpha5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightAlpha6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightAlpha7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightAlpha8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightAlpha9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source


open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

variable {q : SecondActualPrime} {d : OcticFrame q}

theorem OcticFrame.Valid.alpha {μ : PencilSource} (h : d.Valid μ μ)
    (e : μ*secondOriginalEvenRow.d=1)
    (hx : 1<secondV q (μ*secondOriginalEvenRow.x)) :
    let a := d.even
    let b := d.odd
    let t := residue (secondDVR q) d.topT
    H (a 0) (b 0) (b 5)=0 ∧ b 6= -6*t ∧
    ((∃ v : secondK q, -8*a 0+v*a 1=0 ∧ -8*b 0+v*b 1=0 ∧
      40*a 0*b 0-b 5/3+v*(2*t+3*(a 0*b 1+b 0*a 1))=0) ∨
      (a 1=0 ∧ b 1=0 ∧ 2*t+3*(a 0*b 1+b 0*a 1)=0)) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := residue (secondDVR q)
  let a := d.even
  let b := d.odd
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨U,V,g,s⟩ := Sector.projective v i hi hv (secondOcticRatio μ)
  have unit : r V=1 ∨ r U=1 ∧ r V=0 := by
    rcases s with s|⟨s,t⟩
    · exact Or.inl (by rw [s,map_one])
    exact Or.inr ⟨by rw [s,map_one],t⟩
  obtain ⟨p1,p2⟩ := h.pure_boundary hx U V g
  obtain ⟨J,j,l⟩ := h.slope
  have p := h.mixed_boundary e hx U V J g j
  have hH : r d.topH=H (a 0) (b 0) (b 5) := by
    simp only [r,OcticFrame.topH,Octic.Residual.H,map_add,map_mul,map_ofNat,a,b,OcticFrame.even,OcticFrame.odd]
  have hT : r J= -r d.topT := by
    simp only [OcticFrame.topT,map_add,map_mul,map_pow,map_ofNat]
    exact l
  rcases h.head 1 (by rw [map_one,e]) with ⟨_,z,η⟩|⟨X,x,_⟩
  · have zero := hH.symm.trans z
    refine ⟨zero,η,Sector.alpha_projective unit p1 p2 ?_ zero⟩
    dsimp only [r] at hT hH
    simp only [OcticFrame.linkA,OcticFrame.linkF,map_add,map_mul,map_sub,map_ofNat,hT,hH,η] at p
    exact p
  exact (hx.not_ge ((hv _).mp ⟨X,x⟩)).elim

/-- In the unbounded reciprocal chart all three cubic rows descend
simultaneously. Swapping the normalized directions preserves the equations. -/
theorem OcticFrame.Valid.alpha_chart (h : d.Valid secondOriginalEvenRow.d⁻¹ secondOriginalEvenRow.d⁻¹)
    (ho : Odd (secondInertia q)) (hx : 1<secondV q (secondOriginalEvenRow.d⁻¹*secondOriginalEvenRow.x)) :
    let a := d.even
    let b := d.odd
    (b 3=0 ∧ b 4=0 ∧ Axes (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (b 5) 0 (a 3) ∧
      Alpha.Top (a 0) (b 0) (a 1) (b 1) (b 5) 0 (a 3) ∧ b 6= -6*T (b 0) 0 (a 3)) ∨
    (a 3=0 ∧ Axes (b 0) (b 1) (b 2) (a 0) (a 1) (a 2) (b 5) (b 3) (b 4) ∧
      Alpha.Top (b 0) (a 0) (b 1) (a 1) (b 5) (b 3) (b 4) ∧ b 6= -6*T (a 0) (b 3) (b 4)) := by
  obtain ⟨z,η,u⟩ := h.alpha (inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1) hx
  rcases h.orient ho with ⟨p,q,k,_,r,_⟩|⟨p,k,_,r,_⟩
  · rw [r] at η u
    exact Or.inl ⟨p,q,k,⟨z,u⟩,η⟩
  rw [r] at η u
  have h' : H (d.odd 0) (d.even 0) (d.odd 5)=0 := by
    unfold Octic.Residual.H at z ⊢
    linear_combination z
  refine Or.inr ⟨p,k,⟨h',?_⟩,η⟩
  rcases u with ⟨v,a,b,c⟩|⟨a,b,c⟩
  · exact Or.inl ⟨v,b,a,by linear_combination c⟩
  exact Or.inr ⟨b,a,by linear_combination c⟩

#print axioms OcticFrame.Valid.alpha
#print axioms OcticFrame.Valid.alpha_chart

end
end MultiplicationBudget.BReflection.Semilinear
