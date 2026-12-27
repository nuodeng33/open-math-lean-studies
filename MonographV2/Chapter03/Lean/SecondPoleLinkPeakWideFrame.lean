import SecondPoleLinkPeakWideSign
import SecondPoleLinkPhysical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] (v : Valuation K Γ)
    (i : R→+*K) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem rate_pair (t c : K) (ht : 1<v t) (hc : v t<v c) :
    ∃ (μ : K) (p q : R), μ≠0 ∧
      (μ=t/c ∨ μ=c/t^2) ∧ v μ=max (v (t/c)) (v (c/t^2)) ∧
      i p=t/c/μ ∧ i q=c/t^2/μ ∧
      ((μ=c/t^2 ∧ ρ q=1) ∨ (μ=t/c ∧ ρ p=1 ∧ ρ q=0)) := by
  have nt := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have nc := (_root_.map_ne_zero v).mp (zero_lt_one.trans (ht.trans hc)).ne'
  have hp := div_ne_zero nt nc
  have hq := div_ne_zero nc (pow_ne_zero 2 nt)
  rcases le_or_gt (v (t/c)) (v (c/t^2)) with e|e
  · obtain ⟨p,a⟩ := (hv (t/c/(c/t^2))).mpr
      (by rw [map_div₀];exact (div_le_one₀ (pos_of_ne_zero ((_root_.map_ne_zero v).mpr hq))).mpr e)
    exact ⟨_,p,1,hq,Or.inr rfl,(max_eq_right e).symm,a,
      by rw [div_self hq,map_one],Or.inl ⟨rfl,map_one _⟩⟩
  have k : v (c/t^2/(t/c))<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (pos_of_ne_zero ((_root_.map_ne_zero v).mpr hp))).mpr e
  obtain ⟨q,b⟩ := (hv _).mpr k.le
  have z : ρ q=0 := by
    by_contra h
    exact k.ne ((congrArg v b.symm).trans ((residue_unit v i hi hv q).mp h))
  exact ⟨_,1,q,hp,Or.inl rfl,(max_eq_left e.le).symm,
    by rw [div_self hp,map_one],b,Or.inr ⟨rfl,map_one _,z⟩⟩

def wideOther (z μ σ b g r n e p q A : K) : Fin 7→K :=
  ![b,μ*g,μ*σ*r,μ*p*A^2,μ*q,z*n/A,μ*e/A]

include hi hv in
theorem rate_other (z μ σ b g r n e p q A : K)
    (mu : μ≠0) (nz : A≠0) (odd : v A≠1)
    (hn : v n=1) (hp : v p=1) (hq : v q=1) :
    ∃ (B : K) (w : Fin 7→R), B≠0 ∧
      (∀ j, i (w j)=wideOther z μ σ b g r n e p q A j/B) ∧
      (∃ j, ρ (w j)≠0) ∧
      v b≤v B ∧ v (μ*g)≤v B ∧ v (μ*σ*r)≤v B ∧ v μ*v A^2≤v B ∧ v μ≤v B ∧
      v z≤v A*v B ∧ v (μ*e)≤v A*v B ∧
      (ρ (w 3)≠0 ↔ v μ*v A^2=v B) ∧ (ρ (w 4)≠0 ↔ v μ=v B) ∧
      ρ (w 3)*ρ (w 4)=0 := by
  have nq := (_root_.map_ne_zero v).mp (hq.trans_ne one_ne_zero)
  obtain ⟨B,w,hB,u,j,h,_⟩ := select_column v i hi hv (wideOther z μ σ b g r n e p q A)
    ⟨4,mul_ne_zero mu nq⟩
  have pA := pos_of_ne_zero ((_root_.map_ne_zero v).mpr nz)
  have pB := (_root_.map_ne_zero v).mpr hB
  have a : v (μ*p*A^2)≤v B := h 3
  have b' : v (μ*q)≤v B := h 4
  have c : v (z*n/A)≤v B := h 5
  have d : v (μ*e/A)≤v B := h 6
  rw [map_mul,map_mul,map_pow,hp,mul_one] at a
  rw [map_mul,hq,mul_one] at b'
  rw [map_div₀,map_mul,hn,mul_one,div_le_iff₀ pA,mul_comm] at c
  rw [map_div₀,div_le_iff₀ pA,mul_comm (v B)] at d
  have l : ρ (w 3)≠0 ↔ v μ*v A^2=v B := by
    have k : i (w 3)=μ*p*A^2/B := u 3
    rw [residue_unit v i hi hv,k,map_div₀,div_eq_one_iff_eq pB,map_mul,map_mul,map_pow,hp,mul_one]
  have m : ρ (w 4)≠0 ↔ v μ=v B := by
    have k : i (w 4)=μ*q/B := u 4
    rw [residue_unit v i hi hv,k,map_div₀,div_eq_one_iff_eq pB,map_mul,hq,mul_one]
  refine ⟨B,w,hB,u,j,h 0,h 1,h 2,a,b',c,d,l,m,?_⟩
  by_contra bad
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp bad
  have k := (l.mp x).trans (m.mp y).symm
  have k' : v A^2=1 := mul_left_cancel₀ ((_root_.map_ne_zero v).mpr mu)
    (k.trans (mul_one _).symm)
  rcases lt_or_gt_of_ne odd with lt|gt
  · exact (pow_lt_one₀ pA.le lt (show (2:ℕ)≠0 by decide)).ne k'
  exact (one_lt_pow₀ gt (show (2:ℕ)≠0 by decide)).ne k'.symm

#print axioms rate_pair
#print axioms wideOther
#print axioms rate_other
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


def secondWideFirst (μ : PencilSource) : Fin 3→PencilSource :=
  let z := secondOriginalEvenRow
  ![actualSecondShiftedA,μ*z.f,μ*(z.c/z.t^2)*z.s]

def secondWideSecond (μ A : PencilSource) : Fin 7→PencilSource :=
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  wideOther trueParam μ (z.c/z.t^2) secondFiniteShiftedB u.g u.r secondN
    (z.x*secondFiniteActualH.snd) (-secondTrueY 29/8) (Q secondTrueY true) A

structure SecondWide (q : SecondActualPrime) where
  μ : PencilSource
  A : PencilSource
  B : PencilSource
  p : secondDVR q
  l : secondDVR q
  a : Fin 3→secondDVR q
  b : Fin 7→secondDVR q

def SecondWide.Valid {q : SecondActualPrime} (d : SecondWide q) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  let π := z.t/z.c
  let σ := z.c/z.t^2
  d.μ≠0 ∧ d.A≠0 ∧ d.B≠0 ∧ v d.μ=max (v π) (v σ) ∧
  i d.p=π/d.μ ∧ i d.l=σ/d.μ ∧
    ((d.μ=σ ∧ ρ d.l=1) ∨ (d.μ=π ∧ ρ d.p=1 ∧ ρ d.l=0)) ∧
  v d.μ<1 ∧ v d.μ^3*v z.f^2<1 ∧ v d.μ*v z.d<1 ∧
  v d.A=max (v actualSecondShiftedA) (v (d.μ*z.f)) ∧
  v d.A≠1 ∧ v d.A^3<v z.f ∧ v d.μ*v d.A^2<1 ∧ v d.μ*v trueParam<v d.A ∧
  (∀ j,i (d.a j)=secondWideFirst d.μ j/d.A) ∧ (∃ j,ρ (d.a j)≠0) ∧
  (∀ j,i (d.b j)=secondWideSecond d.μ d.A j/d.B) ∧ (∃ j,ρ (d.b j)≠0) ∧
  v secondFiniteShiftedB≤v d.B ∧ v d.μ*v d.A^2≤v d.B ∧ v d.μ≤v d.B ∧
  v trueParam≤v d.A*v d.B ∧
  (ρ (d.b 3)≠0 ↔ v d.μ*v d.A^2=v d.B) ∧ (ρ (d.b 4)≠0 ↔ v d.μ=v d.B) ∧
  ρ (d.b 3)*ρ (d.b 4)=0

theorem second_wide_exists (q : SecondActualPrime) (hq : secondGood q) (h : secondSixBand q) :
    ∃ d : SecondWide q, d.Valid := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  change SixthMiddle v z.a z.d z.f z.t z.c z.s at h
  obtain ⟨μ,p,l,n,which,major,ep,el,rate⟩ := rate_pair v i hi hv z.t z.c h.pole h.band.1
  have nf := (_root_.map_ne_zero v).mp (zero_lt_one.trans h.high.1).ne'
  obtain ⟨A,a,na,ea,live,bd,⟨j,ej⟩⟩ :=
    select_column v i hi hv (secondWideFirst μ) ⟨1,mul_ne_zero n nf⟩
  have eq : v (μ*(z.c/z.t^2)*z.s)=v (μ*z.f) := by
    rw [mul_assoc,map_mul,h.normalized_s,map_mul]
  have mx : v A=max (v actualSecondShiftedA) (v (μ*z.f)) := by
    refine le_antisymm ?_ (max_le (bd 0) (bd 1))
    rw [ej]
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
    exact eq.trans_le (le_max_right _ _)
  obtain ⟨unit,fa,sq,small,ld⟩ := second_six_major q hq h μ A which mx
  obtain ⟨lt,mu,_⟩ := h.dominant which
  obtain ⟨B,b,nb,eb,live',β,_,_,bb,bb',ab,_,side0,side1,separate⟩ :=
    rate_other v i hi hv trueParam μ (z.c/z.t^2) secondFiniteShiftedB u.g u.r secondN
      (z.x*secondFiniteActualH.snd) (-secondTrueY 29/8) (Q secondTrueY true) A n na unit
        (second_intermediate_units q).1 (second_exchanged_unit q) (second_intermediate_units q).2.2
  exact ⟨⟨μ,A,B,p,l,a,b⟩,n,na,nb,major,ep,el,rate,lt,mu,ld,mx,unit,fa,sq,small,ea,live,
    eb,live',β,bb,bb',ab,side0,side1,separate⟩

#print axioms secondWideFirst
#print axioms secondWideSecond
#print axioms SecondWide
#print axioms SecondWide.Valid
#print axioms second_wide_exists

end
end MultiplicationBudget.BReflection.Semilinear
