import SecondPoleLinkPeakUpperSource
import SecondPoleLinkPeakExtraMeasure
import SecondPoleLinkPeakWideFrame
import SecondPoleLinkDualHeads
import FirstPoleSign

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakUpperRaw1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakUpperRaw2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakUpperRaw3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakUpperRaw4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakUpperRaw5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakUpperRaw6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakUpperRaw7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakUpperRaw8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakUpperRaw9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open SecondPole.Window

def secondUpperRaw : Upper.Raw PencilSource :=
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  ⟨actualSecondShiftedA,secondFiniteShiftedB,z.d,trueParam,secondTrueY,
    z.f,u.g,((pOf Y T).coeff 11).snd⟩

theorem second_upper_grade :
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let G := secondDualGrade (fractionSign P31)
    Centered Y 32 ∧ G.Good Y ∧ G.Good T := by
  let S := fractionSign P31
  let G := secondDualGrade S
  have hr (q : ℚ) : G.pure 0 (algebraMap ℚ (DualNumber PencilSource) q) := by
    change _=0 ∧ S (algebraMap ℚ PencilSource q)=algebraMap ℚ PencilSource q
    exact ⟨rfl,map_algebra_rat S.toRingHom q⟩
  dsimp only
  rw [←secondOriginalDual_target_eq]
  exact ⟨AffineB.F_top _,good_F G actual_secondDual_aligned,
    (GeometricMass.section_grade G hr secondOriginalDualSource actual_secondDual_aligned).2.2.2⟩

theorem second_upper_source :
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    Upper.Source secondUpperRaw (read Y) (read T) (read (vOf Y T)) (read (wOf Y T))
      (read (pOf Y T)) (read (lOf Y T)) := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  have tag (j : Fin 31) : secondOriginalTargetLabels j=secondTrueY j*trueParam^(j.val/2%2) := rfl
  have slot (k : Fin 31) : Y.coeff k.val=secondDualTargetLabels secondOriginalTargetLabels k := by
    simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,show ¬k.val=32 by omega,ite_false,zero_add]
  refine (Upper.capture hy ht hY hT).source ?_ ?_ ?_ rfl ?_ ?_ ?_
  · rw [SecondPole.Window.read,ht.a]
    change secondOriginalEvenRow.a=3/8*secondTrueY 30*trueParam+actualSecondShiftedA
    rw [actualSecondShiftedA,tag 30,show (30:Fin 31).val/2%2=1 by decide,pow_one,
      map_div₀,map_ofNat,map_ofNat]
    ring
  · rw [SecondPole.Window.read,ht.b]
    change secondOriginalOddRow.b=3/8*secondTrueY 29+secondFiniteShiftedB
    rw [secondFiniteShiftedB,tag 29,show (29:Fin 31).val/2%2=0 by decide,pow_zero,mul_one,
      map_div₀,map_ofNat,map_ofNat]
    ring
  · rw [SecondPole.Window.read,ht.d];rfl
  · rw [SecondPole.Window.read,ht.L6];rfl
  · rw [SecondPole.Window.read,ht.L5];rfl
  intro i
  rw [SecondPole.Window.read,slot]
  change (if i.val%2=0 then _ else _)=secondOriginalTargetLabels i
  unfold secondDualTargetLabels
  by_cases t : i.val%2=0 <;> simp [t]

theorem second_upper_eta :
    secondOriginalEvenRow.x*secondFiniteActualH.snd=3*secondUpperRaw.e := by
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht := sectionT_ok hy secondOriginalDualRow
  obtain ⟨v,_,w,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  exact (second_dual_heads (w 2).1 (w 1).1 (v 6).1 (v 5).1).2.2.2.2.1

theorem SecondWide.upper_bounds {q : SecondActualPrime} (d : SecondWide q) (h : d.Valid) :
    let v := secondV q
    Upper.Bounds v d.μ (v d.A) (v d.B) secondUpperRaw := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨_,a,b,_,_,_,_,sm,_,ld,mx,_,_,sq,k,_,_,eb,_,be,bb,ub,ab,_⟩ := h
  have pa := pos_of_ne_zero ((_root_.map_ne_zero v).mpr a)
  have pb := pos_of_ne_zero ((_root_.map_ne_zero v).mpr b)
  refine ⟨pa,pb,sm,(le_max_left _ _).trans mx.ge,be,secondAdic_trueParam_small q,
    fun j=>(secondAdic_trueLabels_unit q j).le,fun j=>secondAdic_nat_unit q j,ab,ub,k,sq,bb,ld,
    (le_max_right _ _).trans mx.ge,?_,?_⟩
  · have g : v (d.μ*u.g/d.B)≤1 := (hv _).mp ⟨d.b 1,eb 1⟩
    rwa [map_div₀,div_le_one₀ pb] at g
  have e : v (d.μ*(z.x*secondFiniteActualH.snd)/d.A/d.B)≤1 := (hv _).mp ⟨d.b 6,eb 6⟩
  change v (d.μ*(secondOriginalEvenRow.x*secondFiniteActualH.snd)/d.A/d.B)≤1 at e
  have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  rw [second_upper_eta,mul_left_comm,map_div₀,div_le_one₀ pb,map_div₀,div_le_iff₀ pa,
    map_mul,three,one_mul,mul_comm (v d.B)] at e
  exact e

#print axioms secondUpperRaw
#print axioms second_upper_grade
#print axioms second_upper_source
#print axioms second_upper_eta
#print axioms SecondWide.upper_bounds

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

theorem residual_pair {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let L := lOf Y T
    let U := wbar V W
    let R₀ := shiftR0 Q V
    let R₁ := shiftR1 Q V U
    read R₀ 6=c0 (read V) (read P) ∧ read R₀ 5=d0 (read V) (read P) ∧
      read R₁ 6=c1 (read V) (read W) (read L) ∧ read R₁ 5=d1 (read V) (read W) (read P) (read L) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let U := wbar V W
  let R₀ := shiftR0 Q V
  let R₁ := shiftR1 Q V U
  let J := P/ₘV
  let M := U*L/ₘV
  let g := secondDualGrade S
  have tc := ht.cent
  have hv : Centered V 8 := v_top hy tc
  have hu : Centered U 4 := wbar_top _ _
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy tc)) ht.L7 (by decide)
  have hJ : J.natDegree≤3 := by
    have h : P.natDegree<12 := p_bound tc
    unfold J
    rw [natDegree_divByMonic _ hv.monic,hv.degree]
    omega
  obtain ⟨hV,hP,hW,hl⟩ := finite_high_graded_div g hy tc hY hT
  have hU : g.Good U := by
    have h2 : g.pure 2 (V.coeff 6-W.coeff 2) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 (V.coeff 5-W.coeff 1) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have h8 : V.natDegree%4=0 := by rw [hv.degree]
  have hj : g.Good J := (g.good_div_mod P V hP hV hv.monic h8).1
  have hm : g.Good M := (g.good_div_mod (U*L) V (g.good_mul hU hl) hV hv.monic h8).1
  have hQ : Q=P+V*T := by rw [mul_comm V T];exact (modByMonic_add_div Q T).symm
  have h₀ : P=R₀+V*J := by
    unfold R₀ shiftR0
    rw [hQ,add_modByMonic,self_mul_modByMonic hv.monic,add_zero]
    exact (modByMonic_add_div P V).symm
  obtain ⟨hM,m₂,m₁,hH,_⟩ := second_quadratic_split hy tc ht.L7
  change M.natDegree≤2 at hM
  have h₁ : R₁+V*M=U*J+U*L := by
    have e : R₁+V*shiftH1 Q V U=U*shiftH0 Q V := modByMonic_add_div _ _
    have k : shiftH0 Q V=J+T := by
      unfold shiftH0
      rw [hQ,add_divByMonic,mul_divByMonic_cancel_left _ hv.monic]
    change shiftH1 Q V U=W*U+M at hH
    have l : L+V*W=T := modByMonic_add_div _ _
    rw [hH,k,←l] at e
    linear_combination e
  let r := read R₀
  let s := read R₁
  let v := read V
  let w' := read W
  let u := read U
  let p := read P
  let l := read L
  let j := read J
  let m := read M
  have g0 := capture hy ht hY hT
  have pc (k : ℕ) (hk : k≤11) : p k=r k+convolution v j 8 3 k := by
    rw [←product hV hj hv.degree.le hJ k hk,show p k=pick k (P.coeff k) from rfl,h₀,coeff_add,map_add]
    rfl
  have pc' (k : ℕ) (lo : 8≤k) (up : k≤11) : p k=convolution v j 8 3 k := by
    have b : R₀.natDegree<8 := rem_bound hv.monic hv.degree (by decide)
    rw [pc k up,show r k=pick k (R₀.coeff k) from rfl,
      coeff_eq_zero_of_natDegree_lt (b.trans_le lo),map_zero,zero_add]
  have v8 : v 8=1 := g0.v8
  have v7 : v 7=0 := g0.v7
  have p10 : p 10=0 := g0.p10
  have p9 : p 9=v 6*p 11 := g0.p9
  have j3 : j 3=p 11 := by
    have b := pc' 11 (by decide) (by decide)
    change p 11=0+v 8*j 3 at b
    rw [v8] at b
    linear_combination -b
  have j2 : j 2=0 := by
    have b := pc' 10 (by decide) (by decide)
    change p 10=0+0+v 8*j 2 at b
    rw [p10,v8] at b
    linear_combination -b
  have j1 : j 1=0 := by
    have b := pc' 9 (by decide) (by decide)
    change p 9=0+v 6*j 3+v 7*j 2+v 8*j 1 at b
    rw [p9,v8,v7,j3] at b
    linear_combination -b
  have j0 : j 0=p 8 := by
    have b := pc' 8 (by decide) (by decide)
    change p 8=0+0+v 6*j 2+0+v 8*j 0 at b
    rw [v8,j2] at b
    linear_combination -b
  have u4 : u 4=1 := by unfold u Window.read;rw [hu.top];rfl
  have u3 : u 3=0 := by unfold u Window.read;rw [show U.coeff 3=0 from hu.prev (by decide),map_zero]
  have u2 : u 2=v 6-w' 2 := by
    have z : U.coeff 2=V.coeff 6-W.coeff 2 := by
      unfold U wbar
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
      norm_num
    unfold u Window.read
    rw [z,map_sub]
    rfl
  have u1 : u 1=v 5-w' 1 := by
    have z : U.coeff 1=V.coeff 5-W.coeff 1 := by
      unfold U wbar
      rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
      norm_num
    unfold u Window.read
    rw [z,map_sub]
    rfl
  have u0 : u 0=0 := by unfold u Window.read;rw [show U.coeff 0=0 by simp [U,wbar],map_zero]
  have m2 : m 2=l 6 := by unfold m Window.read;rw [m₂];rfl
  have m1 : m 1=l 5 := by unfold m Window.read;rw [m₁];rfl
  have m0 : m 0=l 4-w' 2*l 6 := by
    have e : U*L=U*L%ₘV+V*M := (modByMonic_add_div _ _).symm
    have c : (U*L%ₘV).natDegree<8 := rem_bound hv.monic hv.degree (by decide)
    have q : convolution u l 4 6 8=convolution v m 8 2 8 := by
      rw [←product hU hl hu.degree.le hL 8 (by decide),←product hV hm hv.degree.le hM 8 (by decide),
        SecondPole.Window.read,e,coeff_add,coeff_eq_zero_of_natDegree_lt c,zero_add]
      rfl
    change 0+u 2*l 6+0+u 4*l 4=0+v 6*m 2+0+v 8*m 0 at q
    rw [u2,u4,v8,m2] at q
    linear_combination -q
  have lin (k : ℕ) (hk : k≤7) :
      s k+convolution v m 8 2 k=convolution u j 4 3 k+convolution u l 4 6 k := by
    rw [←product hV hm hv.degree.le hM k (by omega),←product hU hj hu.degree.le hJ k hk,
      ←product hU hl hu.degree.le hL k (by omega)]
    have t := congrArg (fun a : (DualNumber K)[X]=>pick k (a.coeff k)) h₁
    simp only [coeff_add,map_add] at t
    exact t
  change r 6=c0 v p ∧ r 5=d0 v p ∧ s 6=c1 v w' l ∧ s 5=d1 v w' p l
  refine ⟨?_,?_,?_,?_⟩
  · have h := pc 6 (by decide)
    change p 6=r 6+(0+0+v 4*j 2+0+v 6*j 0) at h
    rw [j2,j0] at h
    unfold c0
    linear_combination -h
  · have h := pc 5 (by decide)
    change p 5=r 5+(0+v 2*j 3+v 3*j 2+v 4*j 1+v 5*j 0) at h
    rw [j3,j2,j1,j0] at h
    unfold d0
    linear_combination -h
  · have h := lin 6 (by decide)
    change s 6+(0+v 4*m 2+0+v 6*m 0)=(0+0+u 4*j 2)+(0+u 0*l 6+0+u 2*l 4+0+u 4*l 2) at h
    rw [m2,m0,j2,u4,u0,u2] at h
    unfold c1
    linear_combination h
  have h := lin 5 (by decide)
  change s 5+(0+v 3*m 2+v 4*m 1+v 5*m 0)=
    (0+u 2*j 3+u 3*j 2+u 4*j 1)+(0+u 0*l 5+u 1*l 4+u 2*l 3+u 3*l 2+u 4*l 1) at h
  rw [m2,m1,m0,u2,u3,u4,u0,u1,j3,j1] at h
  unfold d1
  linear_combination h

#print axioms residual_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
open TrivSqZeroExt

theorem second_pair {S : K≃+*K} {Y T : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) {w : RowInput (DualNumber K)} (ht : SectionOK (R:=DualNumber K) Y w T)
    (hY : (secondDualGrade S).Good Y) (hT : (secondDualGrade S).Good T) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let U := wbar V W
    let R₂ := shiftR2 Q V U
    read R₂ 6=c2 (read V) (read W) (read L) ∧
      read R₂ 5=d2 (read V) (read W) (read L) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let U := wbar V W
  let R₂ := shiftR2 Q V U
  obtain ⟨hV,_,hW,_⟩ := finite_high_graded_div (secondDualGrade S) hy ht.cent hY hT
  have v5 : (V.coeff 5).fst=0 := parity hV 5
  have v3 : (V.coeff 3).fst=0 := parity hV 3
  have w1 : (W.coeff 1).fst=0 := parity hW 1
  obtain ⟨a,b⟩ := quadratic_slots hy ht.cent ht.L7
  change R₂.coeff 6=L.coeff 6-cubicR (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 2)
    (W.coeff 2) (W.coeff 1) (W.coeff 0) at a
  change R₂.coeff 5=L.coeff 5-cubicS (V.coeff 6) (V.coeff 5) (V.coeff 4) (V.coeff 3)
    (V.coeff 1) (W.coeff 2) (W.coeff 1) (W.coeff 0) at b
  constructor
  · change (R₂.coeff 6).fst=(L.coeff 6).fst-(V.coeff 6).fst*(W.coeff 2).fst^2+
      (V.coeff 6).fst*(W.coeff 0).fst+(V.coeff 4).fst*(W.coeff 2).fst-(V.coeff 2).fst+
      (W.coeff 2).fst^3-2*(W.coeff 2).fst*(W.coeff 0).fst
    rw [a]
    simp only [cubicR,fst_sub,fst_mul,v5,w1]
    ring
  change (R₂.coeff 5).snd=(L.coeff 5).snd+(V.coeff 6).fst^2*(W.coeff 1).snd+
    (V.coeff 6).fst*(V.coeff 5).snd*(W.coeff 2).fst-(V.coeff 6).fst*(V.coeff 3).snd-
    4*(V.coeff 6).fst*(W.coeff 2).fst*(W.coeff 1).snd-(V.coeff 5).snd*(W.coeff 2).fst^2+
    (V.coeff 5).snd*(W.coeff 0).fst+(V.coeff 4).fst*(W.coeff 1).snd+
    (V.coeff 3).snd*(W.coeff 2).fst-(V.coeff 1).snd+3*(W.coeff 2).fst^2*(W.coeff 1).snd-
    2*(W.coeff 1).snd*(W.coeff 0).fst
  rw [b]
  simp only [cubicS,snd_sub,snd_add,fst_add,fst_sub,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    v5,v3,w1]
  ring

#print axioms second_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakUpperSecond1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakUpperSecond2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakUpperSecond3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakUpperSecond4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakUpperSecond5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakUpperSecond6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakUpperSecond7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakUpperSecond8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakUpperSecond9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def SecondPole.Upper.Equations {K : Type} [Field K] (z : Upper.Raw K) (V W P L : ℕ→K)
    (x u s r : K) : Prop :=
  Upper.c0 V P+x*Upper.c1 V W L+x^2*Upper.c2 V W L+x^3*(-8*z.a)+z.f*u-x*s=0 ∧
  Upper.d0 V P+x*Upper.d1 V W P L+x^2*Upper.d2 V W L+x^3*(-8*z.b)+z.g*u-x*r=0

theorem second_upper_original :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    Upper.Equations secondUpperRaw (Window.read (vOf Y T)) (Window.read (wOf Y T))
      (Window.read (pOf Y T)) (Window.read (lOf Y T)) z.x z.u z.s u.r := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  let R₃ := shiftR3 J V U
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,_,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨hA',hB',_⟩ := second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change A'.fst=8*actualSecondShiftedA at hA'
  change B'.snd=8*secondFiniteShiftedB at hB'
  obtain ⟨c0,d0,c1,d1⟩ := Upper.residual_pair hy ht hY hT
  obtain ⟨c2,d2⟩ := Upper.second_pair hy ht hY hT
  dsimp only
  rw [Upper.Equations,←c0,←d0,←c1,←d1,←c2,←d2]
  change (R₀.coeff 6).fst+z.x*(R₁.coeff 6).fst+z.x^2*(R₂.coeff 6).fst+
    z.x^3*(-8*actualSecondShiftedA)+z.f*z.u-z.x*z.s=0 ∧
    (R₀.coeff 5).snd+z.x*(R₁.coeff 5).snd+z.x^2*(R₂.coeff 5).snd+
    z.x^3*(-8*secondFiniteShiftedB)+u.g*z.u-z.x*u.r=0
  obtain ⟨hl6,hl5⟩ := pure_reciprocal_top hy ht.cent
  change R₃.coeff 6= -A' at hl6
  change R₃.coeff 5= -B' at hl5
  have he6 := pure_reciprocal_original hy w 6 (by decide)
  have he5 := pure_reciprocal_original hy w 5 (by decide)
  have hE1 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have hE2 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  change (secS Y w).coeff 6=R₀.coeff 6+w.x*R₁.coeff 6+w.x^2*R₂.coeff 6+w.x^3*R₃.coeff 6+
    w.f*w.u-w.x*w.s at he6
  change (secS Y w).coeff 5=R₀.coeff 5+w.x*R₁.coeff 5+w.x^2*R₂.coeff 5+w.x^3*R₃.coeff 5+
    w.g*w.u-w.x*w.r at he5
  rw [hE1,hl6] at he6
  rw [hE2,hl5] at he5
  have h1 := congrArg TrivSqZeroExt.fst he6
  have h2 := congrArg TrivSqZeroExt.snd he5
  obtain ⟨_,_,_,_,_,hx,_,hu,_⟩ := second_original_colors
  change w.x.snd=0 at hx
  change w.u.snd=0 at hu
  simp only [TrivSqZeroExt.fst_zero,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_neg,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,hA'] at h1
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_neg,TrivSqZeroExt.fst_mul,
    show ∀ a b : DualNumber PencilSource, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    pow_succ,pow_zero,hx,hu,hB',one_mul,zero_mul,mul_zero,zero_add,add_zero] at h2
  constructor
  · rw [neg_mul]
    exact h1.symm
  simp only [pow_succ,pow_zero,one_mul,neg_mul]
  exact h2.symm


#print axioms SecondPole.Upper.Equations
#print axioms second_upper_original

end
end MultiplicationBudget.BReflection.Semilinear

