import SecondPoleLinkPeakEightRegions
import SecondPoleLinkPeakEightPoleMiddle
import SecondPoleLinkPeakEightAlpha
import SecondPoleLinkPeakEightAffine
import SecondPoleLinkPeakEightTangent
import SecondPoleLinkPeakEightPoleLong

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightMiddleScale1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleScale2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleScale3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightMiddleScale4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightMiddleScale5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightMiddleScale6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightMiddleScale7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightMiddleScale8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightMiddleScale9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {μ σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


structure MiddleScale (q : SecondActualPrime) where
  scale : PencilSource
  p : secondDVR q
  b : secondDVR q
  D : secondDVR q

def MiddleScale.weights (m : MiddleScale q) : OcticWeights q := ⟨m.p,m.b,1,1,m.D⟩

structure MiddleScale.Valid (m : MiddleScale q) : Prop where
  scale : OcticScale q m.scale ((Z).c/(Z).t^2)
  weights : m.weights.Valid m.scale ((Z).c/(Z).t^2)
  norm : (m.b=1 ∧ m.scale=(Z).c/(Z).t^2) ∨ (ρ m.b=0 ∧ m.p=1)
  d : ρ m.D=0
  p : m.scale*ι m.p=(Z).t/(Z).c

theorem MiddleScale.select (h : secondEightMiddle q) :
    ∃ m : MiddleScale q, m.Valid := by
  change EightMiddle ν (Z).a (Z).d (Z).f (Z).t (Z).c (Z).s at h
  have tn := (ν).pos_iff.mp (zero_lt_one.trans h.large.1)
  have cn := (ν).pos_iff.mp (zero_lt_one.trans (h.large.1.trans h.large.2))
  let a := (Z).t/(Z).c
  let b₀ := (Z).c/(Z).t^2
  have an : a≠0 := div_ne_zero tn cn
  have bn : b₀≠0 := div_ne_zero cn (pow_ne_zero _ tn)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ z, ι z=x) ↔ ν x≤1 := second_scalar_local_iff q
  obtain ⟨p,b,e,j⟩ := Sector.projective ν ι hi hv (a/b₀)
  obtain ⟨u,w,y,z,k⟩ :
      ∃ u, (u=a ∨ u=b₀) ∧ u*ι p=a ∧ u*ι b=b₀ ∧
        ((b=1 ∧ u=b₀) ∨ (ρ b=0 ∧ p=1)) := by
    rcases j with g|⟨g,f⟩
    · refine ⟨b₀,.inr rfl,?_,by rw [g,map_one,mul_one],.inl ⟨g,rfl⟩⟩
      rw [e,g,map_one,one_mul,mul_div_cancel₀ _ bn]
    refine ⟨a,.inl rfl,by rw [g,map_one,mul_one],?_,.inr ⟨f,g⟩⟩
    rw [g,map_one] at e
    linear_combination (norm := (field_simp;ring)) -b₀*e
  have np : ι p≠0 := by intro q0;apply an;rw [←y,q0,mul_zero]
  have nb : ι b≠0 := by intro q0;apply bn;rw [←z,q0,mul_zero]
  have sm := (h.major w).2.1
  have lim : ν (u*(Z).d)<1 := by rw [map_mul];exact sm
  obtain ⟨D,hd⟩ := (hv _).mpr lim.le
  have zz : ρ D=0 := strict_zero ν ι hi hv D (by rwa [hd])
  refine ⟨⟨u,p,b,D⟩,OcticScale.middle h w,?_,k,zz,y⟩
  change OcticWeights.Valid (q:=q) ⟨p,b,1,1,D⟩ u b₀
  refine ⟨np,nb,by change ι 1≠0;rw [map_one];exact one_ne_zero,?_,?_,hd.symm,z⟩
  · change u^2*(ι p*ι b*(Z).t)=1
    rw [show u^2*(ι p*ι b*(Z).t)=u*ι p*(u*ι b)*(Z).t by ring,y,z]
    unfold a b₀
    field_simp
  change u^3*(ι 1*(ι p)^2*ι b*(Z).c)=ι 1
  rw [map_one,one_mul,show u^3*((ι p)^2*ι b*(Z).c)=(u*ι p)^2*(u*ι b)*(Z).c by ring,y,z]
  unfold a b₀
  field_simp

#print axioms MiddleScale
#print axioms MiddleScale.weights
#print axioms MiddleScale.Valid
#print axioms MiddleScale.select

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

structure HighPair (w : Point K) (x u v : K) : Prop where
  a : v*(valueA0 w+x*valueA1 w+x^2*valueA2 w+x^3*(-24*w.a)-x*(3*w.s))+u*(3*w.f)=0
  b : v*(valueB0 w+x*valueB1 w+x^2*valueB2 w+x^3*(-24*w.b)-x*(3*w.r))+u*(3*w.g)=0
  nz : u≠0 ∨ v≠0

structure ReducedPair (a b f g s r P Q x u v : K) : Prop where
  one : v*(-8*a*x^3+5*f*x^2/3+P*(-20*b^2*x^2+g^2/3)-Q*x^2/3-x*s)+u*f=0
  two : v*(-8*b*x^3+5*g*x^2/3-x*r)+u*g=0
  nz : u≠0 ∨ v≠0

variable {w : Point K} {x u v : K}

theorem HighPair.direct (h : HighPair w x u v) (hd : w.d=0) (hp : w.P=0) (hq : w.Q=0) :
    ReducedPair w.a w.b w.f w.g w.s w.r 0 w.L x u v := by
  have m := h.a
  have j := h.b
  simp only [valueA0,valueA1,valueA2,hd] at m
  simp only [valueB0,valueB1,valueB2,hd,hp,hq] at j
  exact ⟨by linear_combination m/3,by linear_combination j/3,h.nz⟩

theorem HighPair.swapped (h : HighPair w x u v) (hd : w.d=0) (hl : w.L=0) :
    ReducedPair w.b w.a w.g w.f w.r w.s w.P w.Q x u v := by
  have m := h.a
  have j := h.b
  simp only [valueA0,valueA1,valueA2,hd,hl] at m
  simp only [valueB0,valueB1,valueB2,hd] at j
  exact ⟨by linear_combination j/3,by linear_combination m/3,h.nz⟩

theorem ReducedPair.quotients (h : ReducedPair a b f g s r P Q x u v)
    (l : Extra.Projection p q a b f g s r n η P Q) (live : ¬(b=0 ∧ g=0 ∧ r=0)) :
    Extra.Quotients a b f g s r P Q x (u/v) := by
  have gg : g≠0 := by
    intro y
    have z : r=0 := by linear_combination (l.row6+y)/2
    have t : b=0 := by linear_combination -(l.row9+3*p*z+2*q*y)/8
    exact live ⟨t,y,z⟩
  have vv : v≠0 := by
    intro y
    have u0 := h.two
    rw [y,zero_mul,zero_add] at u0
    exact (mul_ne_zero (h.nz.resolve_right (not_not.mpr y)) gg) u0
  constructor
  · linear_combination (norm := (field_simp;ring)) h.one/v
  linear_combination (norm := (field_simp;ring)) h.two/v

#print axioms HighPair
#print axioms ReducedPair
#print axioms HighPair.direct
#print axioms HighPair.swapped
#print axioms ReducedPair.quotients
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

def MiddleInitial (w : Point K) (q : K) : Prop :=
  (head w=0 ∧ w.e= -6*extra w) ∨
    ∃ x, w.e=x*head w ∧ -head w*x^2/6-extra w*x+2*w.f*w.g/3=0 ∧
      (q=1 → ∃ u v, HighPair w x u v)

def MiddleOriented (a b f g s r n η P Q q : K) : Prop :=
  (H a b n=0 ∧ η= -6*T b P Q) ∨
    ∃ x, η=x*H a b n ∧ -H a b n*x^2/6-T b P Q*x+2*f*g/3=0 ∧
      (q=1 → ∃ u v, ReducedPair a b f g s r P Q x u v)

theorem MiddleInitial.direct {w : Point K} (h : MiddleInitial w q) (hd : w.d=0)
    (p : w.P=0) (l : w.Q=0) :
    MiddleOriented w.a w.b w.f w.g w.s w.r w.n w.e 0 w.L q := by
  have a : extra w=T w.b 0 w.L := by rw [extra,T,p,l];ring
  have b : head w=H w.a w.b w.n := rfl
  rcases h with ⟨m,n⟩|⟨x,e,z,j⟩
  · exact .inl ⟨m,by rwa [←a]⟩
  refine .inr ⟨x,e,by rwa [←a,←b],?_⟩
  intro k
  obtain ⟨u,v,t⟩ := j k
  exact ⟨u,v,t.direct hd p l⟩

theorem MiddleInitial.swapped {w : Point K} (h : MiddleInitial w q) (hd : w.d=0)
    (l : w.L=0) :
    MiddleOriented w.b w.a w.g w.f w.r w.s w.n w.e w.P w.Q q := by
  have a : extra w=T w.a w.P w.Q := by rw [extra,T,l];ring
  have b : head w=H w.b w.a w.n := by rw [head,H];ring
  rcases h with ⟨m,n⟩|⟨x,e,z,j⟩
  · exact .inl ⟨by rwa [←b],by rwa [←a]⟩
  refine .inr ⟨x,by rwa [←b],?_,?_⟩
  · rw [←a,←b]
    linear_combination z
  intro k
  obtain ⟨u,v,t⟩ := j k
  exact ⟨u,v,t.swapped hd l⟩

theorem MiddleOriented.center (h : MiddleOriented a b f g s r n η P Q q)
    (l : Extra.Projection p q a b f g s r n η P Q)
    (rate : q=1 ∨ (q=0 ∧ p=1)) (pair : P*Q=0)
    (live : ¬(b=0 ∧ g=0 ∧ r=0 ∧ n=0 ∧ η=0))
    (opp : ¬(a=0 ∧ f=0 ∧ s=0 ∧ P=0 ∧ Q=0 ∧ n=0 ∧ η=0)) :
    q=1 ∧ p= -4/3 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ g≠0 ∧ r=g/2 ∧
    η=0 ∧ Q≠0 ∧ n=4*Q*g/3 ∧ H a b n=4*Q*g/3 := by
  have lb : ¬(b=0 ∧ g=0 ∧ r=0) := by
    rintro ⟨b0,g0,r0⟩
    have l7 := l.row7
    have l10 := l.row10
    rw [b0,g0,r0] at l7 l10
    have ez : η=0 := by linear_combination 2*l7
    rw [ez] at l10
    exact live ⟨b0,g0,r0,by linear_combination 3*l10,ez⟩
  obtain ⟨x,u,m⟩ : ∃ x u, Extra.Alternatives q a b f g s r η (H a b n) P Q x u := by
    rcases h with z|⟨x,e,t,k⟩
    · exact ⟨0,0,.inl z⟩
    by_cases j : q=1
    · obtain ⟨y,v,z⟩ := k j
      exact ⟨x,y/v,.inr ⟨e,t,fun _=>z.quotients l lb⟩⟩
    exact ⟨x,0,.inr ⟨e,t,fun a=>(j a).elim⟩⟩
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,_,_,z,t,y⟩ := l.center rate lb opp rfl pair m
  exact ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,z,t,y⟩

#print axioms MiddleInitial
#print axioms MiddleOriented
#print axioms MiddleInitial.direct
#print axioms MiddleInitial.swapped
#print axioms MiddleOriented.center
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightMiddleRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightMiddleRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightMiddleRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightMiddleRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightMiddleRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightMiddleRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightMiddleRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {m : MiddleScale q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

open SecondPole.Sector
local notation "δ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2



theorem MiddleScale.Valid.initial (k : m.Valid)
    (h : d.Valid m.scale δ) :
    MiddleInitial (Sector.Point.map ρ (d.point 1 1 m.D)) (ρ m.b) := by
  let w := Sector.Point.map ρ (d.point 1 1 m.D)
  have e : ι m.D=m.scale*(Z).d := k.weights.d.symm
  have H : ρ d.topH=Sector.head w := by
    simp only [OcticFrame.topH,map_add,map_mul,map_ofNat,Sector.head,w,Sector.Point.map,OcticFrame.point]
  have T : ρ d.topT=Sector.extra w := by
    simp only [OcticFrame.topT,map_add,map_mul,map_pow,map_ofNat,Sector.extra,w,Sector.Point.map,OcticFrame.point]
  change MiddleInitial w (ρ m.b)
  rcases h.head m.D e with ⟨_,a,b⟩|⟨X,hX,a,b⟩
  · rw [H] at a
    rw [T] at b
    exact .inl ⟨a,b⟩
  rw [H] at a
  rw [H,T,k.d] at b
  refine .inr ⟨ρ X,a,?_,?_⟩
  · change -Sector.head w*(ρ X)^2/6-Sector.extra w*ρ X+2*ρ (d.a 1)*ρ (d.b 1)/3=0
    linear_combination b
  intro y
  have u : m.scale=δ := by
    rcases k.norm with ⟨_,a⟩|⟨a,_⟩
    · exact a
    exact (zero_ne_one (a.symm.trans y)).elim
  have valid : d.Valid m.scale m.scale := by rw [u] at h ⊢;exact h
  obtain ⟨U,V,eq,c⟩ := projective ν ι (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) (m.scale^2*(Z).u)
  have t : ι 1=m.scale^2*m.weights.t := by rw [map_one,k.weights.t]
  have z : ι 1=m.scale^3*m.weights.c := k.weights.c.symm
  refine ⟨ρ U,ρ V,valid.integralA _ e 1 1 X U V t z hX eq,
    valid.integralB _ e 1 1 X U V t z hX eq,?_⟩
  rcases c with j|⟨j,_⟩
  · exact .inr (by rw [j,map_one];exact one_ne_zero)
  exact .inl (by rw [j,map_one];exact one_ne_zero)

theorem MiddleScale.Valid.range (k : m.Valid) : ρ m.b=1 ∨ (ρ m.b=0 ∧ ρ m.p=1) := by
  rcases k.norm with ⟨e,_⟩|⟨e,f⟩
  · exact .inl (by rw [e,map_one])
  exact .inr ⟨e,by rw [f,map_one]⟩

#print axioms MiddleScale.Valid.initial
#print axioms MiddleScale.Valid.range

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightMiddleFace1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleFace2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMiddleFace3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightMiddleFace4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightMiddleFace5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightMiddleFace6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightMiddleFace7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightMiddleFace8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightMiddleFace9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {m : MiddleScale q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

open SecondPole.Sector
local notation "δ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2



def OcticFrame.MiddleFace (d : OcticFrame q) : Prop :=
  let a := d.even
  let b := d.odd
  a 0=0 ∧ b 0=0 ∧ b 6=0 ∧ b 3=0 ∧
  ((a 3≠0 ∧ b 4=0 ∧ a 1=0 ∧ a 2=0 ∧ b 1≠0 ∧ b 2=b 1/2 ∧ b 5=4*a 3*b 1/3) ∨
   (b 4≠0 ∧ a 3=0 ∧ b 1=0 ∧ b 2=0 ∧ a 1≠0 ∧ a 2=a 1/2 ∧ b 5=4*b 4*a 1/3))

theorem MiddleScale.Valid.face (k : m.Valid) (h : d.Valid m.scale δ) :
    ρ m.b=1 ∧ ρ m.p= -4/3 ∧ d.MiddleFace := by
  let w := Sector.Point.map ρ (d.point 1 1 m.D)
  have low : PoleSystem w (ρ m.p) (ρ m.b) 1 := by
    simpa only [MiddleScale.weights,map_one] using k.weights.observed h
  have hi : MiddleInitial w (ρ m.b) := k.initial h
  let u := d.even
  let v := d.odd
  have live : ¬(u 0=0 ∧ u 1=0 ∧ u 2=0 ∧ u 3=0) := by
    rintro ⟨a,b,c,e⟩
    obtain ⟨j,t⟩ := h.liveA
    apply t
    change u j=0
    fin_cases j <;> assumption
  have opp : ¬(v 0=0 ∧ v 1=0 ∧ v 2=0 ∧ v 3=0 ∧ v 4=0 ∧ v 5=0 ∧ v 6=0) := by
    rintro ⟨a,b,c,e,f,g,i⟩
    obtain ⟨j,t⟩ := h.liveB
    apply t
    change v j=0
    fin_cases j <;> assumption
  have hd : w.d=0 := k.d
  have ht : w.t=1 := map_one _
  by_cases l : u 3=0
  · have r := low.exchange l ht
    rw [hd,show w.c=1 from map_one _] at r
    have y := hi.swapped hd l
    have lb : ¬(u 0=0 ∧ u 1=0 ∧ u 2=0 ∧ v 5=0 ∧ v 6=0) := by
      rintro ⟨a,b,c,_⟩
      exact live ⟨a,b,c,l⟩
    obtain ⟨e,t,a0,b0,f,s,g,r0,w0,n,E,_⟩ := y.center r.middle_chart k.range h.separate lb opp
    have z : v 3=0 := (mul_eq_zero.mp h.separate).resolve_right n
    exact ⟨e,t,b0,a0,w0,z,.inr ⟨n,l,f,s,g,r0,E⟩⟩
  obtain ⟨p,q0⟩ := h.disjoint l
  have r := low.original p q0 ht
  rw [hd,show w.c=1 from map_one _] at r
  have y := hi.direct hd p q0
  have lb : ¬(v 0=0 ∧ v 1=0 ∧ v 2=0 ∧ v 5=0 ∧ v 6=0) := by
    rintro ⟨a,b,c,f,g⟩
    exact opp ⟨a,b,c,p,q0,f,g⟩
  obtain ⟨e,t,a0,b0,f,s,g,r0,w0,n,E,_⟩ :=
    y.center r.middle_chart k.range (zero_mul _) lb (fun x=>l x.2.2.2.2.1)
  exact ⟨e,t,a0,b0,w0,p,.inl ⟨n,q0,f,s,g,r0,E⟩⟩

#print axioms OcticFrame.MiddleFace
#print axioms MiddleScale.Valid.face

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightCenters1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightCenters2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightCenters3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightCenters4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightCenters5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightCenters6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightCenters7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightCenters8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightCenters9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q
local notation "μ" => secondOriginalEvenRow.d⁻¹
open SecondPole.Sector


def secondMiddlePoint (q : SecondActualPrime) : Prop :=
  let z := secondOriginalEvenRow
  let M := z.c/z.t^2
  let i := primeToField (secondIdeal q)
  let r := residue (secondDVR q)
  secondEightMiddle q ∧ (∃ p : secondDVR q, i p=z.t^3/z.c^2 ∧ r p= -4/3) ∧
    ∃ d : OcticFrame q, d.Valid M M ∧ d.MiddleFace

theorem second_middle_point (hq : secondGood q) (h : secondEightMiddle q) :
    secondMiddlePoint q := by
  obtain ⟨m,k⟩ := MiddleScale.select h
  obtain ⟨f,a⟩ := k.scale.select hq
  obtain ⟨e,b,c⟩ := k.face a
  rcases k.norm with ⟨_,z⟩|⟨y,_⟩
  · refine ⟨h,⟨m.p,?_,b⟩,f,by rwa [z] at a,c⟩
    change EightMiddle ν (Z).a (Z).d (Z).f (Z).t (Z).c (Z).s at h
    have t := (ν).pos_iff.mp (zero_lt_one.trans h.large.1)
    have n := (ν).pos_iff.mp (zero_lt_one.trans (h.large.1.trans h.large.2))
    have j := k.p
    rw [z] at j
    linear_combination (norm := (field_simp;ring)) ((Z).t^2/(Z).c)*j
  exact (zero_ne_one (y.symm.trans e)).elim

theorem second_huge_centers (hq : secondGood q) (ho : Odd (secondInertia q))
    (h : secondEightBand q) (ht : ν (Z).d^2<ν (Z).t) :
    secondMiddlePoint q ∨ secondDeepPoint q := by
  rcases lt_or_ge (ν (Z).d*ν (Z).c) (ν (Z).t^2) with l|l
  · exact .inl (second_middle_point hq
      ⟨h.1.1,h.1.2.1,h.1.2.2,ht,second_octic_shallow hq ho h ht,l,(h.2.2 ht).2⟩)
  obtain ⟨a,d,k,e⟩ := second_octic_tall hq ho h ht l
  exact .inr ⟨ht,a,d,k,k.deep_face ho e⟩

#print axioms secondMiddlePoint
#print axioms second_middle_point
#print axioms second_huge_centers

end
end MultiplicationBudget.BReflection.Semilinear
