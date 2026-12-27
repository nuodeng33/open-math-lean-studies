import SecondPoleLinkPeakWindowTop
import SecondPoleLinkPeakWideRead
import SecondPoleLinkPeakExtraIdentity
import SecondPoleLinkPeakWideFrame
import SecondPoleLinkPeakExtraTerms
import SecondPoleLinkPeakMiddleCenter

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
local instance localHighRaw (R : Type) [CommRing R] [Algebra ℚ R] :
    Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

variable [CharZero K]
theorem capture_zero (S : K ≃+* K) {Y : (DualNumber K)[X]}
    (hy : Centered (R:=DualNumber K) Y 32) (hY : (secondDualGrade S).Good Y) (w : RowInput (DualNumber K))
    (a : (secondDualGrade S).pure 10 w.a) (b : (secondDualGrade S).pure 9 w.b)
    (d : (secondDualGrade S).pure 8 w.d) (x : w.x=0) (f : w.f=0) (g : w.g=0) :
    let T := sectionT Y w
    Relations (read Y) (read T) (read (vOf Y T)) (read (wOf Y T))
      ((pOf Y T).coeff 7).snd := by
  let G := secondDualGrade S
  let T := sectionT Y w
  have hr (q : ℚ) : G.pure 0 (algebraMap ℚ (DualNumber K) q) := by
    change _=0 ∧ S (algebraMap ℚ K q)=algebraMap ℚ K q
    exact ⟨rfl,map_algebra_rat S.toRingHom q⟩
  have hT : G.Good T := finite_high_section_zero_good G hr hy hY w a b d
    (by rw [f];exact G.zero _) (by rw [g];exact G.zero _) x
  have k : SectionOK Y w T := sectionT_ok hy _
  have l : (lOf Y T).natDegree≤7 := Nat.le_of_lt_succ (l_bound hy k.cent)
  have p : (pOf Y T).natDegree≤11 := Nat.le_of_lt_succ (p_bound k.cent)
  have l6 : (lOf Y T).coeff 6=0 := k.L6.trans f
  have l5 : (lOf Y T).coeff 5=0 := k.L5.trans g
  have p11 : (pOf Y T).coeff 11=0 := by rw [k.P11,x,zero_mul]
  have p9 : (pOf Y T).coeff 9=0 := by rw [k.P9,x,mul_zero,zero_mul]
  have hl := degree_drop_of_coeff (degree_drop_of_coeff
    (degree_drop_of_coeff l k.L7 (by decide)) l6 (by decide)) l5 (by decide)
  have hp := degree_drop_of_coeff (degree_drop_of_coeff
    (degree_drop_of_coeff p p11 (by decide)) k.P10 (by decide)) p9 (by decide)
  exact (capture hy k.cent hY hT k.z4 k.z0 hl hp).relations

#print axioms capture_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakWindowRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakWindowRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakWindowRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakWindowRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakWindowRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakWindowRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakWindowRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakWindowRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakWindowRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondWideRaw : Window.Input PencilSource :=
  ⟨actualSecondShiftedA,secondFiniteShiftedB,secondOriginalEvenRow.d,trueParam,secondTrueY⟩

theorem second_wide_constant :
    3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g=
      3*Window.Source.reduced secondWideRaw := by
  let Y := secondOriginalDualTarget
  let w : RowInput (DualNumber PencilSource) := {secondOriginalDualRow with x:=0,f:=0,g:=0}
  let T := sectionT Y w
  let h := (pOf Y T).coeff 7
  let σ := fractionSign P31
  let G := secondDualGrade σ
  have hy : Centered Y 32 := by
    unfold Y
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hY : G.Good Y := by
    unfold Y
    rw [←secondOriginalDual_target_eq]
    exact good_F G actual_secondDual_aligned
  have ht : SectionOK Y w T := sectionT_ok hy _
  have D := good_twelfth G actual_secondDual_aligned
  have e := Window.capture_zero σ hy hY w (D 10) (D 9) (D 8) rfl rfl rfl
  have slot (i : Fin 31) : Window.read Y i.val=secondOriginalTargetLabels i := by
    have hs : Y.coeff i.val=secondDualTargetLabels secondOriginalTargetLabels i := by
      simp only [Y,secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,
        NormalB.series_get,show ¬i.val=32 by omega,ite_false,zero_add]
    rw [Window.read,hs]
    change (if i.val%2=0 then _ else _)=_
    unfold secondDualTargetLabels
    by_cases h : i.val%2=0 <;> simp [h]
  have tag (i : Fin 31) (k : ℕ) (hk : dst₂ i%2=k) :
      secondOriginalTargetLabels i=secondTrueY i*trueParam^k := by
    rw [secondOriginalTargetLabels,MultiplicationBudget.StagesB.scale,hk]
  have t2 : Window.read T 10=secondOriginalEvenRow.a := by rw [Window.read,ht.a];rfl
  have t3 : Window.read T 9=secondOriginalOddRow.b := by rw [Window.read,ht.b];rfl
  have t4 : Window.read T 8=secondOriginalEvenRow.d := by rw [Window.read,ht.d];rfl
  have H : Window.Source secondWideRaw (Window.read Y) (Window.read T)
      (Window.read (vOf Y T)) (Window.read (wOf Y T)) h.snd := by
    refine ⟨e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,t4⟩
    · rw [show Window.read Y 30=secondOriginalTargetLabels 30 from slot 30,tag 30 1 (by decide),pow_one]
      rfl
    · rw [show Window.read Y 29=secondOriginalTargetLabels 29 from slot 29,tag 29 0 (by decide),pow_zero,mul_one]
      rfl
    · rw [show Window.read Y 28=secondOriginalTargetLabels 28 from slot 28,tag 28 0 (by decide),pow_zero,mul_one]
      rfl
    · rw [show Window.read Y 27=secondOriginalTargetLabels 27 from slot 27,tag 27 1 (by decide),pow_one]
      rfl
    · rw [show Window.read Y 26=secondOriginalTargetLabels 26 from slot 26,tag 26 1 (by decide),pow_one]
      rfl
    · rw [show Window.read Y 25=secondOriginalTargetLabels 25 from slot 25,tag 25 0 (by decide),pow_zero,mul_one]
      rfl
    · rw [show Window.read Y 24=secondOriginalTargetLabels 24 from slot 24,tag 24 0 (by decide),pow_zero,mul_one]
      rfl
    · rw [show Window.read Y 23=secondOriginalTargetLabels 23 from slot 23,tag 23 1 (by decide),pow_one]
      rfl
    · rw [show Window.read Y 22=secondOriginalTargetLabels 22 from slot 22,tag 22 1 (by decide),pow_one]
      rfl
    · rw [show Window.read Y 21=secondOriginalTargetLabels 21 from slot 21,tag 21 0 (by decide),pow_zero,mul_one]
      rfl
    · rw [show Window.read Y 19=secondOriginalTargetLabels 19 from slot 19,tag 19 1 (by decide),pow_one]
      rfl
    · rw [t2]
      change secondOriginalEvenRow.a=3/8*secondTrueY 30*trueParam+actualSecondShiftedA
      rw [actualSecondShiftedA,tag 30 1 (by decide),pow_one,map_div₀,map_ofNat,map_ofNat]
      ring
    rw [t3]
    change secondOriginalOddRow.b=3/8*secondTrueY 29+secondFiniteShiftedB
    rw [secondFiniteShiftedB,tag 29 0 (by decide),pow_zero,mul_one,map_div₀,map_ofNat,map_ofNat]
    ring
  have a := (erase_fg hy secondOriginalDualRow).1
  change 3*secondFiniteActualH0=3*h+2*secondOriginalDualRow.f*secondOriginalDualRow.g at a
  have b := congrArg TrivSqZeroExt.snd a
  change 3*secondFiniteActualH0.snd+0*secondFiniteActualH0.fst=
    3*h.snd+0*h.fst+(2*secondOriginalEvenRow.f*secondOriginalOddRow.g+
    (2*secondOriginalDualRow.f.snd+0*secondOriginalEvenRow.f)*secondOriginalDualRow.g.fst) at b
  have hg : secondOriginalDualRow.g.fst=0 := second_original_colors.2.2.2.2.1
  rw [hg] at b
  rw [←H.solutionh]
  linear_combination b

#print axioms secondWideRaw
#print axioms second_wide_constant



/-- Uniform error control at the original place. In particular d itself
can be unbounded. The estimate uses only the two strict rate bounds. -/
theorem SecondWide.minor {q : SecondActualPrime} (d : SecondWide q) (h : d.Valid) :
    let v := secondV q
    v (d.μ^2*(3*secondFiniteActualH0.snd-2*secondOriginalEvenRow.f*secondOriginalOddRow.g))
      <v d.A*v d.B := by
  let v := secondV q
  obtain ⟨_,a,b,_,_,_,_,sm,_,ld,mx,_,_,sq,k,_,_,_,_,be,bb,ub,ab,_⟩ := h
  have hp := mul_pos (pos_of_ne_zero ((_root_.map_ne_zero v).mpr a))
    (pos_of_ne_zero ((_root_.map_ne_zero v).mpr b))
  have e : Window.Bounds v d.μ (v d.A) (v d.B) secondWideRaw :=
    ⟨hp,sm,(le_max_left _ _).trans mx.ge,be,(secondAdic_trueParam_small q).le,
      fun j=>(secondAdic_trueLabels_unit q j).le,fun j=>secondAdic_nat_unit q j,ab,ub,k,sq,bb,ld⟩
  have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  dsimp only
  rw [second_wide_constant,mul_left_comm,map_mul,three,one_mul]
  exact e.minor

def SecondWide.Top {q : SecondActualPrime} (d : SecondWide q) : Prop :=
  let v := secondV q
  let x := secondOriginalEvenRow.x
  let i := primeToField (secondIdeal q)
  let r := IsLocalRing.residue (secondDVR q)
  let a := r (d.a 0)
  let b := r (d.b 0)
  let H := 120*a*b+r (d.b 5)
  let J := -(a*r (d.b 4)+20*a^3*r (d.b 3))
  let η := r (d.b 6)
  (1<v (d.μ*x) ∧ H=0 ∧ η=6*J) ∨
    ∃ X : secondDVR q, i X=d.μ*x ∧ η=r X*H ∧
      -H*(r X)^2/6+J*r X+2*r (d.a 1)*r (d.b 1)/3=0

theorem SecondWide.top {q : SecondActualPrime} (d : SecondWide q) (h : d.Valid) :
    d.Top := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let r := IsLocalRing.residue (secondDVR q)
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨J,hJ,k⟩ := d.slope h
  have e := d.minor h
  obtain ⟨_,a,b,_,_,_,_,_,_,_,_,_,_,_,_,ea,_,eb,_⟩ := h
  have H := (hv _).mp ⟨J,rfl⟩
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero a b))
  rw [hJ,map_div₀,div_le_one₀ pos,map_mul v d.A d.B] at H
  have ha : i (d.a 0)=actualSecondShiftedA/d.A := ea 0
  have hb : i (d.b 0)=secondFiniteShiftedB/d.B := eb 0
  have hn : i (d.b 5)=trueParam*secondN/d.A/d.B := eb 5
  have he : i (d.b 6)=d.μ*(z.x*secondFiniteActualH.snd)/d.A/d.B := eb 6
  let H₀ := 120*d.a 0*d.b 0+d.b 5
  have hH : i H₀=secondFiniteActualH.snd/(d.A*d.B) := by
    unfold H₀
    rw [map_add,map_mul,map_mul,map_ofNat,ha,hb,hn,second_normal_top]
    field_simp
  have he' : i (d.b 6)=d.μ*z.x*secondFiniteActualH.snd/(d.A*d.B) := by
    rw [he]
    field_simp
  obtain ⟨J',hJ',t⟩ := SecondPole.scaled_top v i hi hv z.x z.f u.g secondFiniteActualH.snd
    secondFiniteActualH0.snd secondFiniteActualH1.snd d.A d.B d.μ a b secondFiniteActual_high_zero
    H e (d.a 1) (d.b 1) H₀ (d.b 6) (ea 1) (eb 1) hH he'
  have jk : J'=J := hi (hJ'.trans hJ.symm)
  have h0 : r H₀=120*r (d.a 0)*r (d.b 0)+r (d.b 5) := by
    unfold H₀
    rw [map_add,map_mul,map_mul,map_ofNat]
  rw [jk,k,h0] at t
  exact t

#print axioms SecondWide.minor
#print axioms SecondWide.Top
#print axioms SecondWide.top

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakWideCritical1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakWideCritical2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakWideCritical3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakWideCritical4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakWideCritical5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakWideCritical6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakWideCritical7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakWideCritical8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakWideCritical9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

/-- The remaining seven low equations and the two quotient equations.
The regular and the reciprocal alternatives for the high quadratic
are recovered from the original rows in SecondWide.top. -/
def Lower : Prop :=
  Extra.Projection (r d.p) (r d.l) (r (d.b 0)) (r (d.a 0)) (r (d.b 1)) (r (d.a 1))
    (r (d.b 2)) (r (d.a 2)) (r (d.b 5)) (r (d.b 6)) (r (d.b 3)) (r (d.b 4))

def Upper : Prop :=
  r d.l=1 → ∀ X : R, i X=d.μ*secondOriginalEvenRow.x →
    ∃ U : R, i U=d.μ^2*secondOriginalEvenRow.u ∧
      Extra.Quotients (r (d.b 0)) (r (d.a 0)) (r (d.b 1)) (r (d.a 1)) (r (d.b 2))
        (r (d.a 2)) (r (d.b 3)) (r (d.b 4)) (r X) (r U)

def Center : Prop :=
  r d.l=1 ∧ r d.p= -4/3 ∧ r (d.b 0)=0 ∧ r (d.a 0)=0 ∧ r (d.b 1)=0 ∧ r (d.b 2)=0 ∧
    r (d.a 1)≠0 ∧ r (d.a 2)=r (d.a 1)/2 ∧ r (d.b 6)=0 ∧
    (∃ X U : R, i X=d.μ*secondOriginalEvenRow.x ∧ i U=d.μ^2*secondOriginalEvenRow.u ∧
      r X=0 ∧ r U=0) ∧ r (d.b 4)≠0 ∧ r (d.b 5)=4*r (d.b 4)*r (d.a 1)/3

theorem center (h : d.Valid) (lo : d.Lower) (up : d.Upper) : d.Center := by
  have t := d.top h
  obtain ⟨_,_,_,_,_,_,rate,_,_,_,_,_,_,_,_,_,⟨j,hj⟩,_,⟨k,hk⟩,_,_,_,_,_,_,pair⟩ := h
  have m : r d.l=1 ∨ (r d.l=0 ∧ r d.p=1) :=
    rate.elim (fun w=>Or.inl w.2) (fun w=>Or.inr ⟨w.2.2,w.2.1⟩)
  have live : ¬(r (d.a 0)=0 ∧ r (d.a 1)=0 ∧ r (d.a 2)=0) := by
    rintro ⟨c,l,z⟩
    apply hj
    fin_cases j
    · exact c
    · exact l
    exact z
  have opposite : ¬(r (d.b 0)=0 ∧ r (d.b 1)=0 ∧ r (d.b 2)=0 ∧
      r (d.b 3)=0 ∧ r (d.b 4)=0 ∧ r (d.b 5)=0 ∧ r (d.b 6)=0) := by
    rintro ⟨a,b,c,e,f,g,w⟩
    apply hk
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact e
    · exact f
    · exact g
    exact w
  let H := 120*r (d.a 0)*r (d.b 0)+r (d.b 5)
  have hH : H=120*r (d.b 0)*r (d.a 0)+r (d.b 5) := by unfold H;ring
  have classify := Extra.Projection.center (X:=0) (U:=0) lo m live opposite hH pair
  rcases t with ⟨_,z,e⟩|⟨X,x,e,v⟩
  · have g := classify (Or.inl ⟨z,by rw [e];ring⟩)
    obtain ⟨_,_,_,_,_,_,a,_,_,_,_,b,_,l⟩ := g
    have nz : 4*r (d.b 4)*r (d.a 1)/3≠0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) b) a) (by norm_num)
    exact (nz (l.symm.trans z)).elim
  have alt (U : R) (u : r d.l=1 → Extra.Quotients (r (d.b 0)) (r (d.a 0))
      (r (d.b 1)) (r (d.a 1)) (r (d.b 2)) (r (d.a 2)) (r (d.b 3)) (r (d.b 4)) (r X) (r U)) :
      Extra.Alternatives (r d.l) (r (d.b 0)) (r (d.a 0)) (r (d.b 1)) (r (d.a 1))
        (r (d.b 2)) (r (d.a 2)) (r (d.b 6)) H (r (d.b 3)) (r (d.b 4)) (r X) (r U) := by
    refine Or.inr ⟨e,?_,u⟩
    unfold H
    linear_combination v
  by_cases q1 : r d.l=1
  · obtain ⟨U,u,c⟩ := up q1 X x
    obtain ⟨l,p,a,b,f,s,g,z,k,j,n,hb,hn,_⟩ :=
      Extra.Projection.center lo m live opposite hH pair (alt U (fun _=>c))
    exact ⟨l,p,a,b,f,s,g,z,k,⟨X,U,x,u,j,n⟩,hb,hn⟩
  exact (q1 (Extra.Projection.center lo m live opposite hH pair
    (alt 0 (fun e=>(q1 e).elim))).1).elim

#print axioms Lower
#print axioms Upper
#print axioms Center
#print axioms center
end SecondWide



namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "ρ" => IsLocalRing.residue R

theorem critical_values (h : d.Valid) (k : d.Center) (six : secondSixBand q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    d.μ=z.c/z.t^2 ∧ v d.A=v d.μ*v z.f ∧ v d.μ<v d.A ∧ v d.A<1 ∧
      v d.B=v d.μ ∧ v trueParam=v d.μ^2*v z.f ∧
      v z.t^3=v z.c^2 ∧ v (3*z.t^3+4*z.c^2)<v z.c^2 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at six
  obtain ⟨μ,a,b,_,ep,_,rate,_,_,_,_,unit,_,_,_,ea,_,eb,_,_,bb,_,_,_,q0,_⟩ := h
  obtain ⟨hl,hp,_,_,_,_,g,_,_,_,w,n⟩ := k
  have m : d.μ=z.c/z.t^2 := by
    rcases rate with r|r
    · exact r.1
    exact (zero_ne_one (r.2.2.symm.trans hl)).elim
  have vu (j : R) := residue_unit v i hi hv j
  have vn : ρ (d.b 5)≠0 := by
    rw [n]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) w) g) (by norm_num)
  have va := (vu _).mp g
  have vl := (vu _).mp vn
  have vp := (vu (d.p)).mp (by rw [hp];norm_num)
  have va0 := (_root_.map_ne_zero v).mpr a
  have vb0 := (_root_.map_ne_zero v).mpr b
  have vm := pos_of_ne_zero ((_root_.map_ne_zero v).mpr μ)
  have hvA : v d.A=v d.μ*v z.f := by
    have ef : i (d.a 1)=d.μ*z.f/d.A := ea 1
    rw [ef,map_div₀,div_eq_one_iff_eq va0,map_mul] at va
    exact va.symm
  have hvB := ((q0.mp w).symm : v d.B=v d.μ)
  have small : v d.A<1 := by
    rw [hvB] at bb
    have u : v d.A^2≤1 := (mul_le_mul_iff_right₀ vm).mp (bb.trans_eq (mul_one _).symm)
    rcases lt_or_gt_of_ne unit with u'|u'
    · exact u'
    exact ((one_lt_pow₀ u' (by decide : (2:ℕ)≠0)).not_ge u).elim
  have balance : v trueParam=v d.μ^2*v z.f := by
    have en : i (d.b 5)=trueParam*secondN/d.A/d.B := eb 5
    rw [en,map_div₀,div_eq_one_iff_eq vb0,map_div₀,
      div_eq_iff va0,map_mul,(second_intermediate_units q).1,mul_one,hvB,hvA] at vl
    rw [vl,pow_two,mul_assoc]
  have nt := (_root_.map_ne_zero v).mp (zero_lt_one.trans six.pole).ne'
  have nc := (_root_.map_ne_zero v).mp (zero_lt_one.trans (six.pole.trans six.band.1)).ne'
  change i d.p=z.t/z.c/d.μ at ep
  have ep' : i d.p=z.t^3/z.c^2 := by rw [ep,m];field_simp
  rw [ep',map_div₀,map_pow,map_pow,div_eq_one_iff_eq (pow_ne_zero _ ((_root_.map_ne_zero v).mpr nc))] at vp
  have vanish : ρ (3*d.p+4)=0 := by rw [map_add,map_mul,map_ofNat,map_ofNat,hp];norm_num
  have lt : v (i (3*d.p+4))<1 := lt_of_le_of_ne ((hv _).mp ⟨_,rfl⟩)
    (fun h1=>((vu _).mpr h1) vanish)
  have mark : 3*z.t^3+4*z.c^2=i (3*d.p+4)*z.c^2 := by
    rw [map_add,map_mul,map_ofNat,map_ofNat,ep',add_mul,mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ nc)]
  refine ⟨m,hvA,(lt_mul_of_one_lt_right vm six.high.1).trans_eq hvA.symm,
    small,hvB,balance,vp,?_⟩
  rw [mark,map_mul,map_pow]
  exact mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans (six.pole.trans six.band.1)) 2) lt

#print axioms critical_values
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear
