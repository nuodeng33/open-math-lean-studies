import SecondPoleLinkPeakExtraOcticBox
import SecondPoleLinkPeakEightBands
import SecondPoleLinkPeakUpperSecond
import SecondPoleLinkPeakExtraOcticRec2
import SecondPoleLinkPeakWindowTop
import SecondPoleLinkPeakReciprocal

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


open SecondPole.Window

variable {q : SecondActualPrime} {μ σ : PencilSource} {d : OcticFrame q}

theorem OcticFrame.Valid.data (h : d.Valid μ σ) :
    let v := secondV q
    let I := max (v d.A) (v trueParam)
    let J := max 1 (v d.B)
    let δ := Sector.speed (v μ) (v d.A)
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    δ*I*J≤v d.A*v d.B ∧
      Sector.Data v μ δ I J secondUpperRaw (read Y) (read T)
        (read (vOf Y T)) (read (wOf Y T)) (read (pOf Y T)) (read (lOf Y T)) := by
  let v := secondV q
  let Y := secondOriginalDualTarget
  let I := max (v d.A) (v trueParam)
  let J := max 1 (v d.B)
  have pa := pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.na)
  have pb := pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nb)
  have pm := pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.scale.nonzero)
  obtain ⟨pi,pj,ps,sm,mu,pair,ab⟩ := Sector.aperture pa pb pm h.scale.less
    (secondAdic_trueParam_small q) h.param h.aQ h.bQ h.bP h.small
  have a : v d.A≤I := le_max_left _ _
  have b : v d.B≤J := le_max_right _ _
  refine ⟨ab,⟨pi,pj,ps,sm,mu,pair,fun j=>secondAdic_nat_unit q j⟩,second_upper_source,
    le_max_right _ _,(h.boundA 0).trans a,(h.boundB 0).trans b,?_,(h.boundA 1).trans a,
    (h.boundB 1).trans b,?_,le_max_left _ _,fun j=>(secondAdic_trueLabels_unit q j).le,?_⟩
  · rw [map_mul]
    exact h.scale.speed
  · have e := h.mixed
    have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
    rw [second_upper_eta,mul_left_comm,map_mul,three,one_mul] at e
    exact e.trans (mul_le_mul a b zero_le zero_le)
  intro j
  have k : Y.coeff j.val=secondDualTargetLabels secondOriginalTargetLabels j := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬j.val=32 by omega,ite_false,zero_add]
  have t : read Y j.val=secondOriginalTargetLabels j := by
    rw [SecondPole.Window.read,k]
    change (if j.val%2=0 then _ else _)=_
    unfold secondDualTargetLabels
    by_cases heq : j.val%2=0 <;> simp [heq]
  rw [t,Sector.label]
  change secondTrueY j*trueParam^(j.val/2%2)=(if j.val/2%2=1 then secondTrueY j*trueParam else secondTrueY j)
  rcases (show j.val/2%2=1 ∨ j.val/2%2=0 by omega) with e|e
  · rw [e,pow_one,ite_eq_left rfl]
  rw [e,pow_zero,mul_one,ite_eq_right zero_ne_one]

theorem OcticFrame.Valid.box (h : d.Valid μ σ) :
    let v := secondV q
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let V := read (vOf Y T)
    let W := read (wOf Y T)
    let P := read (pOf Y T)
    let L := read (lOf Y T)
    v (μ^3*Upper.c0 V P)≤v d.A ∧ v (μ^2*Upper.c1 V W L)≤v d.A ∧
      v (μ*Upper.c2 V W L)≤v d.A ∧ v (μ^3*Upper.d0 V P)≤v d.B ∧
      v (μ^2*Upper.d1 V W P L)≤v d.B ∧ v (μ*Upper.d2 V W L)≤v d.B := by
  obtain ⟨ab,k⟩ := h.data
  exact k.reciprocal (pos_of_ne_zero ((_root_.map_ne_zero (secondV q)).mpr h.na))
    (pos_of_ne_zero ((_root_.map_ne_zero (secondV q)).mpr h.nb)) (le_max_left _ _) (le_max_right _ _)
    ab (h.boundA 0) (h.boundB 0) (h.boundA 1) (h.boundB 1)

#print axioms OcticFrame.Valid.data
#print axioms OcticFrame.Valid.box

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

open Window
variable {K : Type} [Field K]

structure CubicGrid (v w u q a b c z : ℕ→K) : Prop where
  v8 : v 8=1
  v7 : v 7=0
  u4 : u 4=1
  u3 : u 3=0
  u2 : u 2=v 6-w 2
  u1 : u 1=v 5-w 1
  u0 : u 0=0
  a12 : a 12=1
  a11 : a 11=0
  b8 : b 8=1
  b7 : b 7=0
  c4 : c 4=1
  c3 : c 3=0
  rowA : ∀ k, k≤18 → (8≤k ∨ k=3) →
    q k=(if k=3 then z 0 else 0)+convolution v a 8 12 k
  rowB : ∀ k, k≤14 → (8≤k ∨ k=3) →
    convolution u a 4 12 k=(if k=3 then z 1 else 0)+convolution v b 8 8 k
  rowC : ∀ k, k≤10 → (8≤k ∨ k=3) →
    convolution u b 4 8 k=(if k=3 then z 2 else 0)+convolution v c 8 4 k

theorem CubicGrid.chain {v w u q a b c z : ℕ→K} (h : CubicGrid v w u q a b c z) :
    Chain v w q a b c z := by
  constructor
  · have t := h.rowA 18 (by decide) (by decide)
    change q 18=0+(0+v 6*a 12+0+v 8*a 10) at t
    rw [h.a12,h.v8] at t
    linear_combination -t
  · have t := h.rowA 17 (by decide) (by decide)
    change q 17=0+(0+v 5*a 12+v 6*a 11+v 7*a 10+v 8*a 9) at t
    rw [h.a12,h.a11,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowA 16 (by decide) (by decide)
    change q 16=0+(0+v 4*a 12+0+v 6*a 10+0+v 8*a 8) at t
    rw [h.a12,h.v8] at t
    linear_combination -t
  · have t := h.rowA 15 (by decide) (by decide)
    change q 15=0+(0+v 3*a 12+v 4*a 11+v 5*a 10+v 6*a 9+v 7*a 8+v 8*a 7) at t
    rw [h.a12,h.a11,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowA 14 (by decide) (by decide)
    change q 14=0+(0+v 2*a 12+0+v 4*a 10+0+v 6*a 8+0+v 8*a 6) at t
    rw [h.a12,h.v8] at t
    linear_combination -t
  · have t := h.rowA 13 (by decide) (by decide)
    change q 13=0+(0+v 1*a 12+v 2*a 11+v 3*a 10+v 4*a 9+v 5*a 8+v 6*a 7+v 7*a 6+v 8*a 5) at t
    rw [h.a12,h.a11,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowA 12 (by decide) (by decide)
    change q 12=0+(0+v 0*a 12+0+v 2*a 10+0+v 4*a 8+0+v 6*a 6+0+v 8*a 4) at t
    rw [h.a12,h.v8] at t
    linear_combination -t
  · have t := h.rowA 11 (by decide) (by decide)
    change q 11=0+(0+v 0*a 11+v 1*a 10+v 2*a 9+v 3*a 8+v 4*a 7+v 5*a 6+v 6*a 5+v 7*a 4+v 8*a 3) at t
    rw [h.a11,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowA 10 (by decide) (by decide)
    change q 10=0+(0+v 0*a 10+0+v 2*a 8+0+v 4*a 6+0+v 6*a 4+0+v 8*a 2) at t
    rw [h.v8] at t
    linear_combination -t
  · have t := h.rowA 9 (by decide) (by decide)
    change q 9=0+(0+v 0*a 9+v 1*a 8+v 2*a 7+v 3*a 6+v 4*a 5+v 5*a 4+v 6*a 3+v 7*a 2+v 8*a 1) at t
    rw [h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowA 8 (by decide) (by decide)
    change q 8=0+(0+v 0*a 8+0+v 2*a 6+0+v 4*a 4+0+v 6*a 2+0+v 8*a 0) at t
    rw [h.v8] at t
    linear_combination -t
  · have t := h.rowA 3 (by decide) (by decide)
    change q 3=z 0+(0+v 0*a 3+v 1*a 2+v 2*a 1+v 3*a 0) at t
    linear_combination -t
  · have t := h.rowB 14 (by decide) (by decide)
    change (0+u 2*a 12+0+u 4*a 10)=0+(0+v 6*b 8+0+v 8*b 6) at t
    rw [h.u2,h.a12,h.u4,h.b8,h.v8] at t
    linear_combination -t
  · have t := h.rowB 13 (by decide) (by decide)
    change (0+u 1*a 12+u 2*a 11+u 3*a 10+u 4*a 9)=0+(0+v 5*b 8+v 6*b 7+v 7*b 6+v 8*b 5) at t
    rw [h.u1,h.a12,h.u2,h.a11,h.u3,h.u4,h.b8,h.b7,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowB 12 (by decide) (by decide)
    change (0+u 0*a 12+0+u 2*a 10+0+u 4*a 8)=0+(0+v 4*b 8+0+v 6*b 6+0+v 8*b 4) at t
    rw [h.u0,h.a12,h.u2,h.u4,h.b8,h.v8] at t
    linear_combination -t
  · have t := h.rowB 11 (by decide) (by decide)
    change (0+u 0*a 11+u 1*a 10+u 2*a 9+u 3*a 8+u 4*a 7)=0+(0+v 3*b 8+v 4*b 7+v 5*b 6+v 6*b 5+v 7*b 4+v 8*b 3) at t
    rw [h.u0,h.a11,h.u1,h.u2,h.u3,h.u4,h.b8,h.b7,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowB 10 (by decide) (by decide)
    change (0+u 0*a 10+0+u 2*a 8+0+u 4*a 6)=0+(0+v 2*b 8+0+v 4*b 6+0+v 6*b 4+0+v 8*b 2) at t
    rw [h.u0,h.u2,h.u4,h.b8,h.v8] at t
    linear_combination -t
  · have t := h.rowB 9 (by decide) (by decide)
    change (0+u 0*a 9+u 1*a 8+u 2*a 7+u 3*a 6+u 4*a 5)=0+(0+v 1*b 8+v 2*b 7+v 3*b 6+v 4*b 5+v 5*b 4+v 6*b 3+v 7*b 2+v 8*b 1) at t
    rw [h.u0,h.u1,h.u2,h.u3,h.u4,h.b8,h.b7,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowB 8 (by decide) (by decide)
    change (0+u 0*a 8+0+u 2*a 6+0+u 4*a 4)=0+(0+v 0*b 8+0+v 2*b 6+0+v 4*b 4+0+v 6*b 2+0+v 8*b 0) at t
    rw [h.u0,h.u2,h.u4,h.b8,h.v8] at t
    linear_combination -t
  · have t := h.rowB 3 (by decide) (by decide)
    change (0+u 0*a 3+u 1*a 2+u 2*a 1+u 3*a 0)=z 1+(0+v 0*b 3+v 1*b 2+v 2*b 1+v 3*b 0) at t
    rw [h.u0,h.u1,h.u2,h.u3] at t
    linear_combination -t
  · have t := h.rowC 10 (by decide) (by decide)
    change (0+u 2*b 8+0+u 4*b 6)=0+(0+v 6*c 4+0+v 8*c 2) at t
    rw [h.u2,h.b8,h.u4,h.c4,h.v8] at t
    linear_combination -t
  · have t := h.rowC 9 (by decide) (by decide)
    change (0+u 1*b 8+u 2*b 7+u 3*b 6+u 4*b 5)=0+(0+v 5*c 4+v 6*c 3+v 7*c 2+v 8*c 1) at t
    rw [h.u1,h.b8,h.u2,h.b7,h.u3,h.u4,h.c4,h.c3,h.v7,h.v8] at t
    linear_combination -t
  · have t := h.rowC 8 (by decide) (by decide)
    change (0+u 0*b 8+0+u 2*b 6+0+u 4*b 4)=0+(0+v 4*c 4+0+v 6*c 2+0+v 8*c 0) at t
    rw [h.u0,h.b8,h.u2,h.u4,h.c4,h.v8] at t
    linear_combination -t
  · have t := h.rowC 3 (by decide) (by decide)
    change (0+u 0*b 3+u 1*b 2+u 2*b 1+u 3*b 0)=z 2+(0+v 0*c 3+v 1*c 2+v 2*c 1+v 3*c 0) at t
    rw [h.u0,h.u1,h.u2,h.u3,h.c3] at t
    linear_combination -t

#print axioms CubicGrid
#print axioms CubicGrid.chain
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {S : K≃+*K}


def slots (a b c : K) : ℕ→K
  | 0 => a
  | 1 => b
  | _ => c

theorem quotient {Q V : (DualNumber K)[X]} {m : ℕ}
    (g : (secondDualGrade S).Good V) (f : (secondDualGrade S).Good (Q/ₘV))
    (v : Centered (R:=DualNumber K) V 8) (u : Centered (R:=DualNumber K) (Q/ₘV) m)
    (k : ℕ) (e : k≤8+m) (s : 8≤k ∨ k=3) :
    read Q k=(if k=3 then read (Q%ₘV) 3 else 0)+convolution (read V) (read (Q/ₘV)) 8 m k := by
  rw [←product g f v.degree.le u.degree.le k e]
  have eq : Q=Q%ₘV+V*(Q/ₘV) := (modByMonic_add_div _ _).symm
  have y := congrArg (fun P : (DualNumber K)[X]=>pick k (P.coeff k)) eq
  change pick k (Q.coeff k)=pick k ((Q%ₘV+V*(Q/ₘV)).coeff k) at y
  rw [coeff_add,map_add] at y
  rcases s with s|rfl
  · have r : (Q%ₘV).natDegree<8 := rem_bound v.monic v.degree (by decide)
    rw [coeff_eq_zero_of_natDegree_lt (r.trans_le s),map_zero] at y
    rw [ite_eq_right (by omega : k≠3)]
    exact y
  rw [ite_eq_left rfl]
  exact y

theorem cubic_capture {Q V W : (DualNumber K)[X]}
    (hq : Centered (R:=DualNumber K) Q 20) (hv : Centered (R:=DualNumber K) V 8)
    (q : (secondDualGrade S).Good Q) (v : (secondDualGrade S).Good V)
    (w : (secondDualGrade S).Good W) :
    let U := wbar V W
    let zs := slots (read (shiftR0 Q V) 3) (read (shiftR1 Q V U) 3) (read (shiftR2 Q V U) 3)
    Chain (read V) (read W) (read Q) (read (shiftH0 Q V)) (read (shiftH1 Q V U))
      (read (shiftH2 Q V U)) zs := by
  let g := secondDualGrade S
  let U := wbar V W
  let A := shiftH0 Q V
  let B := shiftH1 Q V U
  let C' := shiftH2 Q V U
  have hu : Centered U 4 := wbar_top _ _
  have u : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (v 6)) (g.neg (w 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (v 5)) (g.neg (w 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have a : g.Good A := (g.good_div_mod Q V q v hv.monic h8).1
  have b : g.Good B := (g.good_div_mod (U*A) V (g.good_mul u a) v hv.monic h8).1
  have c : g.Good C' := (g.good_div_mod (U*B) V (g.good_mul u b) v hv.monic h8).1
  have ha : Centered A 12 := div_centered hq hv (by decide) (by decide)
  have hb : Centered B 8 := div_centered (hu.mul ha) hv (by decide) (by decide)
  have hc : Centered C' 4 := div_centered (hu.mul hb) hv (by decide) (by decide)
  have e2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  have e1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  have e0 : U.coeff 0=0 := by
    simp only [U,wbar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  change Chain (read V) (read W) (read Q) (read A) (read B) (read C')
    (slots (read (shiftR0 Q V) 3) (read (shiftR1 Q V U) 3) (read (shiftR2 Q V U) 3))
  apply CubicGrid.chain (u:=read U)
  constructor
  · rw [SecondPole.Window.read,hv.top];rfl
  · rw [SecondPole.Window.read,show V.coeff 7=0 from hv.prev (by decide),map_zero]
  · rw [SecondPole.Window.read,hu.top];rfl
  · rw [SecondPole.Window.read,show U.coeff 3=0 from hu.prev (by decide),map_zero]
  · rw [SecondPole.Window.read,e2]
    rfl
  · rw [SecondPole.Window.read,e1]
    rfl
  · rw [SecondPole.Window.read,e0,map_zero]
  · rw [SecondPole.Window.read,ha.top];rfl
  · rw [SecondPole.Window.read,show A.coeff 11=0 from ha.prev (by decide),map_zero]
  · rw [SecondPole.Window.read,hb.top];rfl
  · rw [SecondPole.Window.read,show B.coeff 7=0 from hb.prev (by decide),map_zero]
  · rw [SecondPole.Window.read,hc.top];rfl
  · rw [SecondPole.Window.read,show C'.coeff 3=0 from hc.prev (by decide),map_zero]
  · intro k h s
    exact quotient v a hv ha k (by omega) s
  · intro k h s
    rw [←product u a hu.degree.le ha.degree.le k (by omega)]
    exact quotient v b hv hb k (by omega) s
  intro k h s
  rw [←product u b hu.degree.le hb.degree.le k (by omega)]
  exact quotient v c hv hc k (by omega) s

#print axioms slots
#print axioms quotient
#print axioms cubic_capture
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
