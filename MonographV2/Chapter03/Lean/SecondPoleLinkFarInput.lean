import SecondPoleLinkCubicOriginal
import SecondPoleLinkTenQuadratic
import SecondPoleLinkNear
import SecondPoleLinkFarSystem
import SecondPoleLinkCubicInput
import SecondFiniteActualCubicRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000
variable {R : Type} [CommRing R]

def farCoeff (V W Z : R[X]) :=
  8*Z.coeff 3-top30 V W*Z.coeff 5-top29 V W*Z.coeff 6

theorem farCoeff_good (g : Grade R) {V W Z : R[X]}
    (hv : g.Good V) (hw : g.Good W) (hz : g.Good Z) :
    g.pure 3 (farCoeff V W Z) := by
  have num (n : ℕ) : g.pure 0 (n:R) := by
    induction n with
    | zero => rw [Nat.cast_zero];exact g.zero 0
    | succ n ih => rw [Nat.cast_succ];exact g.add ih g.one
  have h2 : g.pure 0 (2:R) := num 2
  have h3 : g.pure 0 (3:R) := num 3
  have h8 : g.pure 0 (8:R) := num 8
  have h30 : g.pure 2 (top30 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 6))) (g.mul h2 (hw 2))
  have h29 : g.pure 1 (top29 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 5))) (g.mul h2 (hw 1))
  rw [farCoeff,sub_eq_add_neg,sub_eq_add_neg]
  exact g.add (g.add (g.mul h8 (hz 3)) (g.neg (g.period (by decide) (g.mul h30 (hz 5)))))
    (g.neg (g.period (by decide) (g.mul h29 (hz 6))))

variable [Nontrivial R] [Algebra ℚ R]

theorem farCoeff_top {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let Q := Y/ₘT
    farCoeff V W (shiftR3 Q V U)=10*(2*W.coeff 2-V.coeff 6)*(2*W.coeff 1-V.coeff 5)-
      8*hOf Y T := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let Q := Y/ₘT
  have ht : SectionOK Y w T := sectionT_ok hy w
  have hQ : Centered Q 20 := div_centered hy ht.cent (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht.cent
  have hu : Centered U 4 := wbar_top _ _
  have q := finite_centered_div_offset23 hy ht.cent (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  rw [ht.a,ht.b] at q
  obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant hy w
  obtain ⟨u2,u1⟩ := actual_second_wbar_high hy w
  have h := second_finite_reciprocal_leading hQ hv hu w.a w.b (Y.coeff 30) (Y.coeff 29)
    q.1 q.2 v6 v5 u2 u1
  change U.coeff 2=2*Y.coeff 30-5*w.a at u2
  change U.coeff 1=2*Y.coeff 29-5*w.b at u1
  change V.coeff 6=Y.coeff 30-2*w.a at v6
  change V.coeff 5=Y.coeff 29-2*w.b at v5
  change W.coeff 2=3*w.a-Y.coeff 30 at w2
  change W.coeff 1=3*w.b-Y.coeff 29 at w1
  change farCoeff V W (shiftR3 Q V U)=
    10*(2*W.coeff 2-V.coeff 6)*(2*W.coeff 1-V.coeff 5)-
      8*(V.coeff 3-V.coeff 6*W.coeff 1-V.coeff 5*W.coeff 2+2*W.coeff 2*W.coeff 1)
  rw [farCoeff,h.1,h.2.1,h.2.2,top30,top29,u2,u1,v6,v5,w2,w1]
  ring

theorem far_cubic {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (h6 : (secS Y w).coeff 6=0) (h5 : (secS Y w).coeff 5=0) (h3 : (secS Y w).coeff 3=0) :
    let T := sectionT Y w
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let P := pOf Y T
    let L := lOf Y T
    let a := 2*W.coeff 2-V.coeff 6
    let b := 2*W.coeff 1-V.coeff 5
    farCoeff V W (shiftR0 Q V)+w.x*farCoeff V W (shiftR1 Q V U)+
      w.x^2*farCoeff V W (shiftR2 Q V U)+w.x^3*(10*a*b-8*hOf Y T)+
      (4*tenJ W P L+3*(a*w.g+b*w.f)-12*P.coeff 11)*w.u+5*w.x*(a*w.r+b*w.s)=0 := by
  let z := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let P := pOf Y T
  let L := lOf Y T
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hQ : Centered Q 20 := div_centered hy ht.cent (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ht.cent
  have hu : Centered U 4 := wbar_top _ _
  have hq : secQuot Y z=Q := by
    change Y/ₘ(T+C 0*W+C 0*X^2+C 0*X+C 0)=Y/ₘT
    simp only [map_zero,zero_mul,add_zero]
  have hc : secC Y z=V-C w.x*U := by
    change V-(C w.x*U+C 0)=V-C w.x*U
    rw [map_zero,add_zero]
  have aux (j : ℕ) (hj : 4<j ∨ j=3) :
      (secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff j=
        (shiftR0 Q V).coeff j+w.x*(shiftR1 Q V U).coeff j+
        w.x^2*(shiftR2 Q V U).coeff j+w.x^3*(shiftR3 Q V U).coeff j := by
    rw [erase_t hy w j hj]
    change (secS Y z).coeff j=_
    rw [secS,hq,hc,variable_octic_high hQ.degree.le hv hu w.x j hj]
  have h := (actual_second_corrected_shift hy w).2.2.1
  rw [h6,h5,h3,aux 3 (by decide),aux 6 (by decide),aux 5 (by decide)] at h
  have htop : farCoeff V W (shiftR3 Q V U)=10*(2*W.coeff 2-V.coeff 6)*
      (2*W.coeff 1-V.coeff 5)-8*hOf Y T := farCoeff_top hy w
  change farCoeff V W (shiftR0 Q V)+w.x*farCoeff V W (shiftR1 Q V U)+
      w.x^2*farCoeff V W (shiftR2 Q V U)+w.x^3*(10*(2*W.coeff 2-V.coeff 6)*
      (2*W.coeff 1-V.coeff 5)-8*hOf Y T)+
      (4*tenJ W P L+3*((2*W.coeff 2-V.coeff 6)*w.g+(2*W.coeff 1-V.coeff 5)*w.f)-
      12*P.coeff 11)*w.u+5*w.x*((2*W.coeff 2-V.coeff 6)*w.r+(2*W.coeff 1-V.coeff 5)*w.s)=0
  rw [←htop,tenJ,show L.coeff 6=w.f from ht.L6,show L.coeff 5=w.g from ht.L5,
    show P.coeff 11=w.x*hOf Y T from ht.P11]
  unfold farCoeff top30 top29
  obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant hy w
  change V.coeff 6=Y.coeff 30-2*w.a at v6
  change V.coeff 5=Y.coeff 29-2*w.b at v5
  change W.coeff 2=3*w.a-Y.coeff 30 at w2
  change W.coeff 1=3*w.b-Y.coeff 29 at w1
  rw [v6,v5,w2,w1]
  linear_combination -h

#print axioms farCoeff
#print axioms farCoeff_good
#print axioms farCoeff_top
#print axioms far_cubic

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {K : Type} [Field K]

theorem far_scalar (x u c₀ c₁ c₂ A B f g s r j e h : DualNumber K) (a b H J : K)
    (hx : x.snd=0) (hu : u.snd=0) (hA : A.snd=0) (hB : B.fst=0)
    (ha : A.fst=8*a) (hb : B.snd=8*b) (hj : j.snd=2*J) (hh : 3*h.snd=H)
    (he : x.fst*H=3*e.snd)
    (hrow : c₀+x*c₁+x^2*c₂+x^3*(10*A*B-8*h)+
      (4*j+3*(A*g+B*f)-12*e)*u+5*x*(A*r+B*s)=0) :
    3*c₀.snd+3*c₁.snd*x.fst+3*c₂.snd*x.fst^2+
    (1920*a*b-8*H)*x.fst^3+
    (24*J+72*(a*g.snd+b*f.fst)-12*(x.fst*H))*u.fst-
    x.fst*(-120*(a*r.snd+b*s.fst))=0 := by
  have h := congrArg TrivSqZeroExt.snd hrow
  simp only [pow_succ,pow_zero,one_mul,snd_zero,snd_add,snd_sub,fst_add,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    fst_mul,
    show (3:DualNumber K).fst=(3:K) from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (4:DualNumber K).fst=(4:K) from rfl,show (4:DualNumber K).snd=0 from rfl,
    show (5:DualNumber K).fst=(5:K) from rfl,show (5:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    show (10:DualNumber K).fst=(10:K) from rfl,show (10:DualNumber K).snd=0 from rfl,
    show (12:DualNumber K).fst=(12:K) from rfl,show (12:DualNumber K).snd=0 from rfl,
    hx,hu,hA,hB,ha,hb,hj,zero_mul,mul_zero,zero_add,add_zero] at h
  linear_combination 3*h+8*x.fst^3*hh-12*u.fst*he

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem far_infinity (x u c₀ c₁ c₂ c₃ f s : K) (M : Γ) (hm : 0<M)
    (hx : 1<v x) (hc₀ : v c₀≤M) (hc₁ : v c₁≤M) (hc₂ : v c₂≤M) (hs : v s≤M)
    (he : c₀+c₁*x+c₂*x^2+c₃*x^3+f*u-x*s=0) :
    v (c₃+f*(u/x^3))<M := by
  have hx0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans hx).ne'
  have h : c₃+f*(u/x^3)= -(c₀/x^3+(c₁-s)/x^2+c₂/x) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hx0)
    linear_combination (norm := (field_simp;ring)) he
  have aux (n : ℕ) (hn : n≠0) (y : K) (hy : v y≤M) : v (y/x^n)<M := by
    rw [map_div₀,map_pow,div_lt_iff₀ (pow_pos (zero_lt_one.trans hx) n)]
    exact hy.trans_lt (lt_mul_of_one_lt_right hm (one_lt_pow₀ hx hn))
  rw [h,v.map_neg]
  exact v.map_add_lt (v.map_add_lt (aux 3 (by decide) _ hc₀)
    (aux 2 (by decide) _ (v.map_sub_le hc₁ hs))) (by simpa only [pow_one] using aux 1 (by decide) _ hc₂)

#print axioms far_scalar
#print axioms far_infinity
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3400000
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
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

/-- High cubic in the physical field. Its leading coefficient does not
involve the possibly unbounded fourth-degree translation. -/
theorem second_far_cube_read (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let x := z.x
    let H := secondFiniteActualH.snd
    let J := secondFiniteActualH1.snd
    let M := v A*v B
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    ∃ c₀ c₁ c₂ : PencilSource, c₀=3*(farCoeff (vOf Y T) (wOf Y T) secondPureIntercept).snd ∧
      v c₀≤M ∧ v c₁≤M ∧ v c₂≤M ∧
      c₀+c₁*x+c₂*x^2+(1920*a*b-8*H)*x^3+
        (24*J+72*(a*u.g+b*z.f)-12*(x*H))*z.u-x*(-120*(a*u.r+b*z.s))=0 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let g := secondFiniteValGrade v (v A) (v B) F.small.le
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  obtain ⟨hT,_,hV,_,hW,_⟩ := second_undisplaced_grade q A B hA0 hB0 F.small.le F.param
    F.big F.a F.b hd F.f F.g
  have hTarget : g.Good Y := secondFinite_target_grade q A B F.small.le F.param F.big
  obtain ⟨h₀,h₁,h₂⟩ := pure_reciprocal_pair g hy ht.cent hTarget hT hV hW
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hA',hB',hA₀,hB₀,hξ,hJ',_⟩ :=
    second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  have hh : 3*(hOf Y T).snd=secondFiniteActualH.snd := by
    have h : 3*hOf Y T=secondFiniteActualH := (actual_second_H_constant hy w).2.2.2.2
    have hh := congrArg TrivSqZeroExt.snd h
    change 3*(hOf Y T).snd+0*(hOf Y T).fst=secondFiniteActualH.snd at hh
    rwa [zero_mul,add_zero] at hh
  have h6 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have h5 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  have h3 : (secS Y w).coeff 3=0 := congrFun secondOriginalDual_rows_zero (3:Fin 11)
  have h := far_scalar w.x w.u (farCoeff V W R₀) (farCoeff V W R₁) (farCoeff V W R₂)
    A' B' w.f w.g w.s w.r (tenJ W P L) (P.coeff 11) (hOf Y T)
    actualSecondShiftedA secondFiniteShiftedB secondFiniteActualH.snd secondFiniteActualH1.snd
    secondFiniteActualX_snd_zero secondFiniteActualU_snd_zero hA₀ hB₀ hA' hB' hJ' hh hξ
    (far_cubic hy w h6 h5 h3)
  have aux (R : (DualNumber PencilSource)[X]) (hR : g.Good R) :
      v (3*(farCoeff V W R).snd)≤v A*v B := by
    rw [map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul]
    exact (farCoeff_good g hV hW hR).2
  exact ⟨_,_,_,rfl,aux R₀ h₀,aux R₁ h₁,aux R₂ h₂,h⟩

theorem second_far_infinity (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (hd : secondV q secondOriginalEvenRow.d≤1)
    (hx : 1<secondV q secondOriginalEvenRow.x) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let a := actualSecondShiftedA
    let b := secondFiniteShiftedB
    let k := z.u/z.x^3
    let H := secondFiniteActualH.snd
    let J := secondFiniteActualH1.snd
    v (-8*a+z.f*k)<v A ∧ v (-8*b+u.g*k)<v B ∧
    v (1920*a*b-8*H+(24*J+72*(a*u.g+b*z.f)-12*(z.x*H))*k)<v A*v B := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  have hp := zero_lt_one.trans_le F.big
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp hp.ne'
  obtain ⟨a₀,a₁,a₂,b₀,b₁,b₂,_,_,ha₀,ha₁,ha₂,_,hb₀,hb₁,hb₂,_,ha,hb⟩ :=
    second_cubic_read q A B hA0 hB0 F.small.le F.param F.big F.a F.b hd F.f F.g 0 A B
      (by rw [map_zero];exact zero_lt_one) F.pos hp F.small
      (by rw [map_zero,zero_mul];exact zero_le)
      (by rw [map_zero,zero_mul];exact zero_le) F.alpha F.beta
  obtain ⟨c₀,c₁,c₂,_,hc₀,hc₁,hc₂,hc⟩ := second_far_cube_read q A B F hd
  refine ⟨far_infinity v z.x z.u a₀ a₁ a₂ (-8*a) z.f z.s _ F.pos hx ha₀ ha₁ ha₂ F.s
    (by linear_combination ha),
    far_infinity v z.x z.u b₀ b₁ b₂ (-8*b) u.g u.r _ hp hx hb₀ hb₁ hb₂ F.r
    (by linear_combination hb),?_⟩
  have hs : v (-120*(a*u.r+b*z.s))≤v A*v B := by
    rw [map_mul,v.map_neg,show v 120=1 from secondAdic_nat_unit q 120 (by decide),one_mul]
    apply v.map_add_le
    · rw [map_mul];exact mul_le_mul F.alpha F.r zero_le zero_le
    rw [map_mul,mul_comm];exact mul_le_mul F.s F.beta zero_le zero_le
  exact far_infinity v z.x z.u c₀ c₁ c₂ _ _ _ _ (mul_pos F.pos hp) hx hc₀ hc₁ hc₂ hs hc

#print axioms second_far_cube_read
#print axioms second_far_infinity


end
end MultiplicationBudget.BReflection.Semilinear
