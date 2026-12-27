import SecondPoleLinkPeakEightObserved
import SecondPoleLinkPeakEightSystem
import FirstPeakOcticSmallEnd
import FirstPeakOcticUnitEnd
import FirstPeakOcticDeepEnd
import SecondPoleLinkPeakMiddleCenter

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightWeights1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightWeights2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightWeights3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightWeights4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightWeights5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightWeights6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightWeights7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightWeights8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightWeights9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {μ σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


/-- The parameters p and b record the two inverse scales in the
quartic pole chart. The finite numerator C is allowed to vanish. -/
structure OcticWeights (q : SecondActualPrime) where
  p : secondDVR q
  b : secondDVR q
  e : secondDVR q
  C : secondDVR q
  D : secondDVR q

def OcticWeights.t (u : OcticWeights q) := ι u.p*ι u.b*(Z).t
def OcticWeights.c (u : OcticWeights q) := ι u.e*(ι u.p)^2*ι u.b*(Z).c
def OcticWeights.s (u : OcticWeights q) := ι u.b*(Z).s
def OcticWeights.r (u : OcticWeights q) := ι u.b*(Y₀).r

structure OcticWeights.Valid (u : OcticWeights q) (μ σ : PencilSource) : Prop where
  np : ι u.p≠0
  nb : ι u.b≠0
  ne : ι u.e≠0
  t : μ^2*u.t=1
  c : μ^3*u.c=ι u.C
  d : μ*(Z).d=ι u.D
  s : μ*(ι u.b)=σ

variable {u : OcticWeights q}
theorem OcticWeights.Valid.product (b : u.Valid μ σ) (x : PencilSource) :
    μ^2*(ι u.b*x)=μ*σ*x := by
  rw [←b.s,sq];ac_rfl

theorem OcticWeights.Valid.point (b : u.Valid μ σ) (h : d.Valid μ σ) :
    Sector.Point.map ι (d.point 1 u.C u.D)=
      Sector.sample secondUpperRaw μ u.t u.c u.s u.r d.A d.B := by
  have na := h.na
  have nb := h.nb
  have n : ι (d.b 5)=trueParam*secondN/(d.A*d.B) := by
    rw [show ι (d.b 5)=trueParam*secondN/d.A/d.B from h.lower 5]
    field_simp
  have e : ι (d.b 6)=μ*(3*secondUpperRaw.e)/(d.A*d.B) := by
    rw [←second_upper_eta]
    rw [show ι (d.b 6)=μ*((Z).x*secondFiniteActualH.snd)/d.A/d.B from h.lower 6]
    field_simp
  have s : ι (d.a 2)=μ^2*u.s/d.A := by rw [OcticWeights.s,b.product];exact h.upper 2
  have r : ι (d.b 2)=μ^2*u.r/d.B := by rw [OcticWeights.r,b.product];exact h.lower 2
  dsimp only [Sector.Point.map,OcticFrame.point,Sector.sample]
  rw [map_one,←b.t,←b.c,←b.d,n,e,s,r,h.upper 0,h.upper 1,h.upper 3,h.lower 0,h.lower 1,h.lower 3,h.lower 4]
  rfl

theorem OcticWeights.Valid.radius (b : u.Valid μ σ) (h : d.Valid μ σ) :
    Sector.Radius ν μ (ν d.A) (ν d.B) secondUpperRaw u.t u.c u.s u.r := by
  have ma : Sector.Margin (ν μ) (ν d.A) (ν d.B) (ν trueParam) :=
    ⟨pos_of_ne_zero ((_root_.map_ne_zero ν).mpr h.na),pos_of_ne_zero ((_root_.map_ne_zero ν).mpr h.nb),
      h.scale.less,h.small,secondAdic_trueParam_small q,h.param,h.aQ,h.bQ,h.bP⟩
  refine ⟨ma,h.data.2.scale.num,h.data.2.target,⟨h.boundA 0⟩,⟨h.boundB 0⟩,⟨h.boundA 1⟩,
    ⟨h.boundB 1⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩,h.data.2.d,?_,?_⟩
  · rw [OcticWeights.s,b.product]
    exact h.boundA 2
  · rw [OcticWeights.r,b.product]
    exact h.boundB 2
  · have e := h.mixed
    have three : ν 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
    rwa [second_upper_eta,mul_left_comm,map_mul,three,one_mul] at e
  · rw [b.t,map_one]
  exact (second_scalar_local_iff q _).mp ⟨u.C,b.c.symm⟩

#print axioms OcticWeights
#print axioms OcticWeights.Valid
#print axioms OcticWeights.t
#print axioms OcticWeights.c
#print axioms OcticWeights.s
#print axioms OcticWeights.r
#print axioms OcticWeights.Valid.product
#print axioms OcticWeights.Valid.point
#print axioms OcticWeights.Valid.radius

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightPoleSystem1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleSystem2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightPoleSystem3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightPoleSystem4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightPoleSystem5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightPoleSystem6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightPoleSystem7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightPoleSystem8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightPoleSystem9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q} {μ σ : PencilSource}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

variable {u : OcticWeights q}

theorem OcticWeights.Valid.observed (b : u.Valid μ σ) (h : d.Valid μ σ) :
    Sector.PoleSystem (Sector.Point.map ρ (d.point 1 u.C u.D))
      (ρ u.p) (ρ u.b) (ρ u.e) := by
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht := sectionT_ok hy secondOriginalDualRow
  have a := Final.quotient_tail hy ht hY hT
  have l := Front.relation hy ht hY hT
  obtain ⟨ab,k⟩ := h.data
  apply Sector.pole_specialize ι (primeToField_injective (secondIdeal q))
    (second_scalar_local_iff q) h.na h.nb (b.radius h) ab (le_max_left _ _) (le_max_right _ _)
    a l k _ (b.point h) _ _ _ b.np b.nb b.ne
  rw [OcticWeights.t,OcticWeights.c,OcticWeights.s,OcticWeights.r,
    inv_mul_cancel_left₀ (mul_ne_zero b.np b.nb),
    inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero b.ne (pow_ne_zero 2 b.np)) b.nb),
    inv_mul_cancel_left₀ b.nb,inv_mul_cancel_left₀ b.nb]
  exact second_octic_lower

#print axioms OcticWeights.Valid.observed

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

def oriented (a f s b g r n η P Q c d : K) : Point K :=
  ⟨b,a,g,f,r,s,1,c,n,η,P,Q,0,d⟩

omit [CharZero K] in
theorem PoleSystem.exchange {w : Point K} (h : PoleSystem w p q e) (l : w.L=0) (t : w.t=1) :
    PoleSystem (oriented w.b w.g w.r w.a w.f w.s w.n w.e w.P w.Q w.c w.d) p q e := by
  have k : oriented w.b w.g w.r w.a w.f w.s w.n w.e w.P w.Q w.c w.d=w := by
    unfold oriented
    rw [←l,←t]
  rw [k]
  exact h

theorem PoleSystem.original {w : Point K} (h : PoleSystem w p q e)
    (u : w.P=0) (v : w.Q=0) (t : w.t=1) :
    PoleSystem (oriented w.a w.f w.s w.b w.g w.r w.n w.e 0 w.L w.c w.d) p q e := by
  constructor
  · have m := h.r4
    simp [oriented,Slice.edge,Slice.atPole,projected4,t,u,v] at m ⊢
    linear_combination m
  · have m := h.r6
    simp [oriented,Slice.edge,Slice.atPole,projected6,projected5,t,u,v] at m ⊢
    linear_combination m
  · have m := h.r5
    simp [oriented,Slice.edge,Slice.atPole,projected5,projected6,t] at m ⊢
    linear_combination m
  · have m := h.r7
    simp [oriented,Slice.edge,Slice.atPole,projected7,t,u,v] at m ⊢
    linear_combination m
  · have m := h.r9
    simp [oriented,Slice.edge,Slice.atPole,projected9,projected8,t,u,v] at m ⊢
    linear_combination m/3
  · have m := h.r8
    simp [oriented,Slice.edge,Slice.atPole,projected8,projected9,t] at m ⊢
    linear_combination 3*m
  · have m := h.r10
    simp [oriented,Slice.edge,Slice.atPole,projected10,t,u,v] at m ⊢
    linear_combination m

#print axioms oriented
#print axioms PoleSystem.exchange
#print axioms PoleSystem.original
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

theorem PoleSystem.small_chart (h : PoleSystem (oriented a f s b g r n η P Q c 1) 1 0 1)
    (ax : Axes a f s b g r n P Q) (h0 : Head a f b g n η P Q) : False := by
  apply small (d:=c) ax h0
  · have m := h.r4
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected4,oriented] at m
    linear_combination m/27
  · have m := h.r6
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected6,oriented] at m
    linear_combination m/3
  · have m := h.r5
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected5,oriented] at m
    linear_combination m/3
  · have m := h.r7
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected7,oriented] at m
    unfold H T
    linear_combination m/18
  · have m := h.r9
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected9,oriented] at m
    linear_combination m/9
  · have m := h.r8
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected8,oriented] at m
    linear_combination m/3
  · have m := h.r10
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected10,oriented] at m
    linear_combination m/6

#print axioms PoleSystem.small_chart
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

theorem PoleSystem.unit_chart (h : PoleSystem (oriented a f s b g r n η P Q c 1) 0 1 1)
    (ax : Axes a f s b g r n P Q) (h0 : Head a f b g n η P Q) (hd : c≠0)
    (high : H a b n≠0 → P=0 → Q=0 →
      g=0 ∨ ∃ u : K, -40*b+(u+2)*g=0 ∧
        600*a*b-120*a*b*u+(a*g+b*f)*(3*u-34)+2*f*g+(-u+5/3)*n=0) : False := by
  apply unit ax h0 hd
  · have m := h.r4
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected4,oriented] at m
    linear_combination m/27
  · have m := h.r6
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected6,oriented] at m
    linear_combination m/3
  · have m := h.r5
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected5,oriented] at m
    linear_combination m/3
  · have m := h.r7
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected7,oriented] at m
    unfold H T
    linear_combination m/18
  · have m := h.r9
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected9,oriented] at m
    linear_combination m/9
  · have m := h.r8
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected8,oriented] at m
    linear_combination m/3
  · have m := h.r10
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected10,oriented] at m
    unfold H T
    linear_combination m/6
  exact high

#print axioms PoleSystem.unit_chart
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

theorem PoleSystem.deep_chart (h : PoleSystem (oriented a f s b g r n η P Q 1 1) 0 1 0)
    (ax : Axes a f s b g r n P Q) :
    b≠0 ∧ a≠0 ∧ f=0 ∧ g=0 ∧ r=0 ∧ s=0 ∧ η=0 ∧ P=0 ∧ Q=0 ∧ n= -120*a*b := by
  apply deep_face ax
  · have m := h.r4
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected4,oriented] at m
    linear_combination m/27
  · have m := h.r6
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected6,oriented] at m
    linear_combination m/3
  · have m := h.r5
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected5,oriented] at m
    linear_combination m/3
  · have m := h.r7
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected7,oriented] at m
    unfold H T
    linear_combination m/18
  · have m := h.r9
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected9,oriented] at m
    linear_combination m/9
  · have m := h.r8
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected8,oriented] at m
    linear_combination m/3
  · have m := h.r10
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected10,oriented] at m
    unfold H T
    linear_combination m/6

#print axioms PoleSystem.deep_chart
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r n η P Q p q c d e : K}

theorem PoleSystem.middle_chart (h : PoleSystem (oriented a f s b g r n η P Q 1 0) p q 1)
    : Extra.Projection p q a b f g s r n η P Q := by
  constructor
  · have m := h.r4
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected4,oriented] at m
    linear_combination m/27
  · have m := h.r6
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected6,oriented] at m
    linear_combination m/3
  · have m := h.r5
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected5,oriented] at m
    linear_combination m/3
  · have m := h.r7
    rw [Slice.atPole,ite_eq_right (by decide),Slice.edge] at m
    simp only [projected7,oriented] at m
    linear_combination m/18
  · have m := h.r9
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected9,oriented] at m
    linear_combination m/9
  · have m := h.r8
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected8,oriented] at m
    linear_combination m/3
  · have m := h.r10
    rw [Slice.atPole,ite_eq_left rfl,Slice.edge] at m
    simp only [projected10,oriented] at m
    linear_combination m/6

#print axioms PoleSystem.middle_chart
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
