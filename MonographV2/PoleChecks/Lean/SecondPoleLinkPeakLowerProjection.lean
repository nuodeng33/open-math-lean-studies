import SecondPoleLinkPeakLowerSeven
import SecondPoleLinkPeakExtraC0Terms1
import SecondPoleLinkPeakExtraD0Terms3
import SecondPoleLinkPeakExtraMid4
import SecondPoleLinkPeakExtraFinalBounds

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakLowerRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakLowerRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakLowerRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakLowerRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakLowerRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakLowerRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakLowerRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakLowerRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakLowerRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

theorem integral_H0 (h : d.Valid) :
    ∃ J : R, i J=d.μ^2*secondFiniteActualH0.snd/(d.A*d.B) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have a := d.upper_bounds h
  have k := d.minor h
  have h₂ : v 2=1 := by simpa using secondAdic_nat_unit q 2 (by decide)
  have h₃ : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  have p := mul_pos a.posA a.posB
  have t : v (2*(d.μ*z.f)*(d.μ*u.g))≤v d.A*v d.B := by
    rw [map_mul,map_mul,h₂,one_mul]
    exact mul_le_mul a.f a.g zero_le zero_le
  have e := v.map_add_le k.le t
  change v (d.μ^2*(3*secondFiniteActualH0.snd-2*z.f*u.g)+2*(d.μ*z.f)*(d.μ*u.g))≤_ at e
  rw [show d.μ^2*(3*secondFiniteActualH0.snd-2*z.f*u.g)+2*(d.μ*z.f)*(d.μ*u.g)=
    3*(d.μ^2*secondFiniteActualH0.snd) by ring,map_mul,h₃,one_mul] at e
  apply (second_scalar_local_iff q _).mpr
  change v (_/(d.A*d.B))≤1
  rw [map_div₀,map_mul v d.A,div_le_one₀ p]
  exact e

theorem row56 (h : d.Valid) (m : secondSixBand q) :
    -r (d.b 1)+2*r (d.b 2)+r (d.b 3)*(-r d.p*r d.l*(r (d.a 1))^2/3+
      (r d.p)^2*(r (d.a 2))^2)=0 ∧ -r (d.a 1)+2*r (d.a 2)=0 := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let O := Window.read (Y%ₘT)
  let W := Window.read (wOf Y T)
  let V := Window.read (vOf Y T)
  let P := Window.read (pOf Y T)
  let H := secondFiniteActualH0.snd
  let e := secondUpperRaw.e
  have Hm := d.upper_bounds h
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨_,_,_,_,_,_,etc,_,ecc,esc,erc⟩ := second_original_colors
  obtain ⟨raw1,raw2⟩ := Front.raw_pair hy ht hY hT etc ecc esc erc
    (second_actual_low_vanish 10 (by decide)) (second_actual_low_vanish 9 (by decide))
  have ce : P 7-P 11*V 4=H := by
    have h' := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [show H=secondFiniteActualH0.snd from rfl,←h']
    change P 7-P 11*V 4=P 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+P 11*V 4)
    rw [e0,zero_mul,zero_add]
  obtain ⟨even,odd⟩ := Front.clean_pair (O:=O) second_upper_source z.t z.c z.s u.r H ce raw1 raw2
  obtain ⟨J,hJ⟩ := d.integral_H0 h
  obtain ⟨_,bo,bo',_⟩ := d.remainders h m
  have inp := d.inputs h m
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have tn := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.pole).ne'
  have cn := (_root_.map_ne_zero v).mp ((zero_lt_one.trans m.pole).trans m.band.1).ne'
  obtain ⟨mn,an,bn,_,ep,eq,_,_,sm,_,_,_,af,sq,_,ea,_,eb,_⟩ := h
  obtain ⟨bw,bv,bl,bz⟩ := Front.edges sm af inp
  have ee : i (d.b 6)=d.μ*(3*e)/d.A/d.B := by
    unfold e
    rw [←second_upper_eta]
    exact eb 6
  have ba : v (d.μ*d.A^2)<1 := by rw [map_mul,map_pow];exact sq
  have beta : i (d.b 0)*d.B=secondUpperRaw.b := by
    rw [show i (d.b 0)=secondUpperRaw.b/d.B from eb 0,div_mul_cancel₀ _ bn]
  constructor
  · refine Front.pure_odd v i hi hv d.μ d.A d.B z.t z.c z.f u.g z.s u.r e
      (secondTrueY 29) (O 9) H (V 6) (W 2) (V 6*W 2+W 0) (P 8) (SecondPole.Upper.d0 V P)
      d.p d.l (d.b 0) (d.a 1) (d.b 1) (d.a 2) (d.b 2) (d.b 6) (d.b 3) J
      an bn tn cn mn ep eq (ea 1) (eb 1) (ea 2) (eb 2) ee (eb 3) hJ ?_ bo' bv bw ba bl bz
      (Hm.decays_d0 second_upper_source)
    rw [beta]
    exact odd
  exact Front.pure_even v i hi hv d.μ d.A z.t z.c z.f z.s (O 10) (W 2) (P 8)
    (SecondPole.Upper.c0 V P) d.p d.l (d.a 1) (d.a 2) an tn cn mn ep eq (ea 1) (ea 2)
    even bo bw bz (Hm.decays_c0 second_upper_source)

#print axioms integral_H0
#print axioms row56
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K] [CharZero K]
variable {x : Upper.Raw K} {Y T V W P L O : ℕ→K}

theorem seventh (k : Upper.Source x Y T V W P L) (t c s r H J : K)
    (e : P 7-P 11*V 4=H)
    (j : 2*L 3+P 11-2*W 1*L 6-2*W 2*L 5=2*J)
    (even : O 10-t^2*L 6+2*c*s-W 2*s^2-s*P 8-t*Upper.c0 V P=0)
    (odd : O 9-t^2*L 5+c*(2*r-V 6*P 11)-W 1*s^2+2*V 6*s*r-
      s*(P 7-P 11*T 8)-r*P 8+
      t*(V 5*P 8-P 5-W 2*P 7+P 11*(T 6-W 0*V 6))=0)
    (mixed : O 7+t*(-P 3-W 2*P 5-W 1*P 6-W 0*P 7+T 7*P 8)+
      t^2*(-L 3-W 1*L 6-W 2*L 5+P 11)-c*P 7+
      s*(-P 5+P 11*T 6)-r*P 6-2*t*(s*L 5+r*L 6)+2*c*(s*V 5+r*V 6)+
      s^2*(V 3-T 7)+2*s*r*V 4=0) :
    let D := adjustedE Y V
    adjustedO Y O+t*Upper.m0 T V W P L+
      t^2*(-J+3*x.e/2-6*(x.a*x.g+x.b*x.f))-c*H-c*x.e*D+
      s*adjustedU Y T V W P+r*adjustedV Y P-
      2*t*(s*x.g+r*x.f)-4*c*(s*x.b+r*x.a)+
      s^2*(12*x.a*x.b+x.a*x.y 29/4+x.b*Y 30/4)+2*s*r*D=0 := by
  dsimp only
  unfold adjustedE adjustedO adjustedU adjustedV Upper.m0 Upper.d0
  rw [←e,←k.p9,←k.l6,←k.l7]
  have rj : J=L 3+P 11/2-W 1*L 6-W 2*L 5 := by linear_combination -j/2
  rw [rj]
  rw [k.lo6] at odd
  rw [k.lo6,k.lo5] at mixed ⊢
  simp only [k.solveV2,k.solveV3,k.solveW2,k.solveW3,k.tag2,k.tag3] at even odd mixed ⊢
  linear_combination mixed-x.y 29/4*even-x.y 30*x.z/4*odd

#print axioms seventh
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {R : Type} [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R→+*K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a,i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

variable [CharZero K] [CharZero (IsLocalRing.ResidueField R)]

include hi hv in
theorem row7 (μ A B t c a b f g s r e y w o M D U V H J : K)
    (p q α β F G S T E P W L : R)
    (am : A≠0) (bm : B≠0) (tn : t≠0) (cn : c≠0) (mn : μ≠0)
    (ep : i p=t/c/μ) (eq : i q=c/t^2/μ)
    (ea : i α=a/A) (eb : i β=b/B)
    (ef : i F=μ*f/A) (eg : i G=μ*g/B)
    (es : i S=μ*(c/t^2)*s/A) (er : i T=μ*(c/t^2)*r/B)
    (ee : i E=μ*(3*e)/A/B) (em : i P=μ*(-w/8)*A^2/B)
    (ej : i W=μ^2*H/(A*B)) (el : i L=μ*J/(A*B))
    (row : o+t*M+t^2*(-J+3*e/2-6*(a*g+b*f))-c*H-c*e*D+
      s*U+r*V-2*t*(s*g+r*f)-4*c*(s*b+r*a)+
      s^2*(12*a*b+a*w/4+b*y/4)+2*s*r*D=0)
    (bo : v (μ^5*o)<v A*v B) (bd : v (μ*D)<1)
    (bu : v (μ^3*(U-(-(-w/8)*f^2/3)))<v B)
    (bv : v (μ^3*V)<v A)
    (bk : v (μ^3*(M+2*a*(-w/8)*f^2))<v A*v B)
    (ba : v (μ*A^2)<1) (by0 : v (μ*A*y)<1) :
    ρ E/2-6*(ρ β*ρ F+ρ α*ρ G)-4*(ρ β*ρ S+ρ α*ρ T)-
      2*ρ p*(ρ G*ρ S+ρ F*ρ T)-ρ q*ρ W-ρ L+
      ρ P*(-2*ρ α*(ρ F)^2*ρ p*ρ q-2*ρ α*(ρ p)^2*(ρ S)^2-
        (ρ p)^2*ρ q*(ρ F)^2*ρ S/3)=0 := by
  let z := 6*E-72*(β*F+α*G)-48*(β*S+α*T)-24*p*(G*S+F*T)-12*q*W-12*L+
    P*(-24*α*F^2*p*q-24*α*p^2*S^2-4*p^2*q*F^2*S)
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero am bm))
  have ho : v (μ^5*o/(A*B))<1 := by
    rw [map_div₀,div_lt_one₀ pos,map_mul v A B]
    exact bo
  have hk : v (μ^3*(M+2*a*(-w/8)*f^2)/(A*B))<1 := by
    rw [map_div₀,div_lt_one₀ pos,map_mul v A B]
    exact bk
  have hu : v (μ^3*(U-(-(-w/8)*f^2/3))/B)<1 := by
    rw [map_div₀,div_lt_one₀ (pos_of_ne_zero ((_root_.map_ne_zero v).mpr bm))]
    exact bu
  have hx : v (μ^3*V/A)<1 := by
    rw [map_div₀,div_lt_one₀ (pos_of_ne_zero ((_root_.map_ne_zero v).mpr am))]
    exact bv
  have y0 : i z=i (-12*p^2*q^2)*(μ^5*o/(A*B))+
      i (-12*p*q)*(μ^3*(M+2*a*(-w/8)*f^2)/(A*B))+
      i (4*q*E-24*p^2*S*T)*(μ*D)+
      i (-12*p^2*q*S)*(μ^3*(U-(-(-w/8)*f^2/3))/B)+
      i (-12*p^2*q*T)*(μ^3*V/A)+
      i (-144*p^2*S^2*α*β)*(μ*A^2)+i (-3*p^2*S^2*β)*(μ*A*y) := by
    unfold z
    simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,ep,eq,ea,eb,ef,eg,es,er,ee,em,ej,el]
    linear_combination (norm := (field_simp;ring)) 12*μ/(t^2*A*B)*row
  have hz : ρ z=0 := by
    apply strict_zero v i hi hv
    rw [y0]
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
      (v.map_add_lt (v.map_add_lt (small_lift v i hv _ ho)
        (small_lift v i hv _ hk)) (small_lift v i hv _ bd))
      (small_lift v i hv _ hu)) (small_lift v i hv _ hx))
      (small_lift v i hv _ ba)) (small_lift v i hv _ by0)
  unfold z at hz
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat] at hz
  linear_combination hz/12

#print axioms row7
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakLowerProjection1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakLowerProjection2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakLowerProjection3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakLowerProjection4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakLowerProjection5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakLowerProjection6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakLowerProjection7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakLowerProjection8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakLowerProjection9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)
local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)


theorem H0_zero (h : d.Valid) (Z : R)
    (e : i Z=d.μ^2*secondFiniteActualH0.snd/(d.A*d.B)) :
    r Z=2*r (d.a 1)*r (d.b 1)/3 := by
  let v := secondV q
  let f := secondOriginalEvenRow.f
  let g := secondOriginalOddRow.g
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a,i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have k := d.minor h
  obtain ⟨_,a,b,_,_,_,_,_,_,_,_,_,_,_,_,ea,_,eb,_⟩ := h
  have pos := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero a b))
  have ef : i (d.a 1)=d.μ*f/d.A := ea 1
  have eg : i (d.b 1)=d.μ*g/d.B := eb 1
  have t : r (3*Z-2*d.a 1*d.b 1)=0 := by
    apply strict_zero v i hi hv
    rw [show i (3*Z-2*d.a 1*d.b 1)=d.μ^2*(3*secondFiniteActualH0.snd-2*f*g)/(d.A*d.B) by
      simp only [map_mul,map_ofNat,map_sub,e,ef,eg]
      field_simp
      ring,map_div₀,div_lt_one₀ pos,map_mul v d.A]
    exact k
  simp only [map_sub,map_mul,map_ofNat] at t
  linear_combination t/3

theorem row7 (h : d.Valid) (m : secondSixBand q) :
    r (d.b 6)/2-6*(r (d.b 0)*r (d.a 1)+r (d.a 0)*r (d.b 1))-
      4*(r (d.b 0)*r (d.a 2)+r (d.a 0)*r (d.b 2))-
      2*r d.p*(r (d.b 1)*r (d.a 2)+r (d.a 1)*r (d.b 2))-
      2*r d.l*r (d.b 1)*r (d.a 1)/3+
      (20*r (d.a 0)^3*r (d.b 3)+r (d.a 0)*r (d.b 4))+
      r (d.b 3)*(-2*r (d.a 0)*r (d.a 1)^2*r d.p*r d.l-
        2*r (d.a 0)*r d.p^2*r (d.a 2)^2-r d.p^2*r d.l*r (d.a 1)^2*r (d.a 2)/3)=0 := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let O := Window.read (Y%ₘT)
  let W := Window.read (wOf Y T)
  let V := Window.read (vOf Y T)
  let P := Window.read (pOf Y T)
  let H := secondFiniteActualH0.snd
  let e := secondUpperRaw.e
  have Hm := d.upper_bounds h
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨_,_,_,_,_,_,etc,_,ecc,esc,erc⟩ := second_original_colors
  obtain ⟨raw1,raw2⟩ := Front.raw_pair hy ht hY hT etc ecc esc erc
    (second_actual_low_vanish 10 (by decide)) (second_actual_low_vanish 9 (by decide))
  have ce : P 7-P 11*V 4=H := by
    have h' := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [show H=secondFiniteActualH0.snd from rfl,←h']
    change P 7-P 11*V 4=P 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+P 11*V 4)
    rw [e0,zero_mul,zero_add]
  let L := Window.read (lOf Y T)
  let U := Window.read T
  let y := Window.read Y
  let J := secondFiniteActualH1.snd
  have j : 2*L 3+P 11-2*W 1*L 6-2*W 2*L 5=2*J := by
    have a := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.1
    change (tenJ (wOf Y T) (pOf Y T) (lOf Y T)).snd=2*J at a
    have z1 : ((wOf Y T).coeff 1).fst=0 := (hW 1).1
    have z2 : ((wOf Y T).coeff 2).snd=0 := (hW 2).1
    rw [tenJ] at a
    change 2*L 3+0*((lOf Y T).coeff 3).fst+P 11-
      (2*((wOf Y T).coeff 1).fst*((lOf Y T).coeff 6).snd+
        (2*W 1+0*((wOf Y T).coeff 1).fst)*L 6)-
      (2*W 2*L 5+(2*((wOf Y T).coeff 2).snd+0*W 2)*((lOf Y T).coeff 5).fst)=2*J at a
    rw [z1,z2] at a
    linear_combination a
  obtain ⟨Z,hZ⟩ := d.integral_H0 h
  have hz := d.H0_zero h Z hZ
  obtain ⟨J',hJ,j₀⟩ := d.slope h
  have inp := d.inputs h m
  have rt := d.rate h m
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at m
  have tn := (_root_.map_ne_zero v).mp (zero_lt_one.trans m.pole).ne'
  have cn := (_root_.map_ne_zero v).mp ((zero_lt_one.trans m.pole).trans m.band.1).ne'
  have vanish : (Y%ₘdFactor T (wOf Y T) w.t w.c w.s w.r).coeff 7=0 := by
    have x : (secRsub Y w).coeff 7=0 := congrFun secondOriginalDual_rows_zero (7:Fin 11)
    rw [secRsub,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w 7 (by decide)] at x
    have k : (secV Y w).coeff 7=0 := (v_top hy ht.cent).prev (by decide)
    rw [k,mul_zero,sub_zero] at x
    exact x
  have a7 := Front.seven hy ht hY hT etc ecc esc erc tn vanish
  have eq7 := Front.seventh (O:=O) second_upper_source z.t z.c z.s u.r H J ce j raw1 raw2 a7
  obtain ⟨bo,bd,bu,bv⟩ := Front.corrected inp (Front.relation hy ht hY hT) rt
  obtain ⟨mn,an,bn,_,ep,eq,_,_,sm,_,_,_,af,sq,_,ea,_,eb,_⟩ := h
  have ee : i (d.b 6)=d.μ*(3*e)/d.A/d.B := by
    unfold e
    rw [←second_upper_eta]
    exact eb 6
  have ba : v (d.μ*d.A^2)<1 := by rw [map_mul,map_pow];exact sq
  have by0 : v (d.μ*d.A*y 30)<1 :=
    Front.weights sm af (inp.y 30 (by decide))
  have z0 := Front.row7 v i hi hv d.μ d.A d.B z.t z.c actualSecondShiftedA
    secondFiniteShiftedB z.f u.g z.s u.r e (y 30) (secondTrueY 29)
    (Front.adjustedO y O) (SecondPole.Upper.m0 U V W P L) (Front.adjustedE y V)
    (Front.adjustedU y U V W P) (Front.adjustedV y P) H J
    d.p d.l (d.a 0) (d.b 0) (d.a 1) (d.b 1) (d.a 2) (d.b 2) (d.b 6) (d.b 3) Z J'
    an bn tn cn mn ep eq (ea 0) (eb 0) (ea 1) (eb 1) (ea 2) (eb 2) ee (eb 3)
    hZ hJ eq7 bo bd bu bv (Hm.decays_m0 second_upper_source) ba by0
  rw [hz,j₀] at z0
  linear_combination z0

#print axioms H0_zero
#print axioms row7
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear
