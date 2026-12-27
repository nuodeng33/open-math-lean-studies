import SecondPoleLinkPeakEightTangent
import FirstPeakOcticVerticalP
import FirstPeakOcticVerticalQ

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K] [CharZero K]
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

def flip (a f b g t n P Q : K) : Point K :=
  ⟨b,a,g,f,0,0,t,0,n,0,P,Q,0,1⟩

structure Test (w : Point K) (X U D S R : K) : Prop where
  nz : X≠0 ∨ U≠0 ∨ D≠0
  high : -3*head w+2*w.f*w.g-6*extra w=0
  first : valueB0 w+2*w.t*(3*w.g)=0
  mixed : valueM0 w+2*w.t*(24*(-extra w-head w)+72*(w.a*w.g+w.b*w.f))=0
  r4 : -9*X*head w+D*value4 w=0
  r5 : 6*S+D*value5 w=0
  r6 : 6*R+D*value6 w=0
  r7 : -6*X*head w-18*X*extra w-72*(w.a*R+w.b*S)+D*value7 w=0
  r8 : X*valueA1 w+3*w.f*U-12*S+D*value8 w=0
  r9 : 3*X*valueB1 w+9*w.g*U-36*R-36*w.P*w.a*S+D*value9 w=0

#print axioms Test
#print axioms flip

variable {a b f g t n P Q X U D S R : K} {w : Point K}


omit [CharZero K] in
theorem Test.normal (h : Test (flip a f (b*g) g t (n*g) P Q) X U D (S*g) R)
    (k : g≠0) : Test (flip a f b 1 t n (P*g^2) Q) X U D S R := by
  obtain ⟨live,h0,h1,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ k
    simp only [head,extra,flip] at h0 ⊢
    linear_combination h0
  · simp only [valueB0,flip] at h1 ⊢
    linear_combination h1
  · apply mul_left_cancel₀ k
    simp only [head,extra,valueM0,flip] at h3 ⊢
    linear_combination h3
  · apply mul_left_cancel₀ k
    simp only [head,value4,flip] at h4 ⊢
    linear_combination h4
  · apply mul_left_cancel₀ k
    simp only [value5,flip] at h5 ⊢
    linear_combination h5
  · simp only [value6,flip] at h6 ⊢
    linear_combination h6
  · apply mul_left_cancel₀ k
    simp only [head,extra,value7,flip] at h7 ⊢
    linear_combination h7
  · apply mul_left_cancel₀ k
    simp only [valueA1,value8,flip] at h8 ⊢
    linear_combination h8
  · simp only [valueB1,value9,flip] at h9 ⊢
    linear_combination h9

theorem Tangent.exchange (h : Tangent w X U D S R) (k : Center w) (l : w.L=0) :
    Test (flip w.b w.g w.a w.f w.t w.n w.P w.Q) X U D S R := by
  have nz := h.active
  have k1 := k.initial.b
  have k3 := k.initial.m
  refine ⟨nz,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have m := k.high
    simp only [head,extra,flip] at m ⊢
    rw [l] at m
    linear_combination m
  · have m := k1
    simp only [valueB0,flip] at m ⊢
    rw [k.d] at m
    linear_combination m
  · have m := k3
    simp only [head,extra,valueM0,flip] at m ⊢
    rw [k.d,k.e,l] at m
    linear_combination m
  · have m := h.r4
    simp only [head,value4,flip] at m ⊢
    rw [k.d,k.s,k.c,k.e,k.r,l] at m
    linear_combination m
  · have m := h.r5
    simp only [value5,flip] at m ⊢
    rw [k.d,k.c,k.s,l] at m
    linear_combination m
  · have m := h.r6
    simp only [value6,flip] at m ⊢
    rw [k.d,k.c,k.s,k.r] at m
    linear_combination m
  · have m := h.r7
    simp only [head,extra,value7,flip] at m ⊢
    rw [k.d,k.s,k.c,k.e,k.r,l] at m
    linear_combination m
  · have m := h.r8
    simp only [valueA1,value8,flip] at m ⊢
    rw [k.d,k.c,k.s,l] at m
    linear_combination m
  · have m := h.r9
    simp only [valueB1,value9,flip] at m ⊢
    rw [k.d,k.c,k.s,k.r] at m
    linear_combination m

theorem Tangent.original (h : Tangent w X U D S R) (k : Center w) (p : w.P=0) (q : w.Q=0) :
    Test (flip w.a w.f w.b w.g w.t w.n 0 w.L) X U D R S := by
  have nz := h.active
  have k1 := k.initial.a
  have k3 := k.initial.m
  refine ⟨nz,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have m := k.high
    simp only [head,extra,flip] at m ⊢
    rw [p,q] at m
    linear_combination m
  · have m := k1
    simp only [valueB0,valueA0,flip] at m ⊢
    rw [k.d] at m
    linear_combination m
  · have m := k3
    simp only [head,extra,valueM0,flip] at m ⊢
    rw [k.d,k.e,p,q] at m
    linear_combination m
  · have m := h.r4
    simp only [head,value4,flip] at m ⊢
    rw [k.d,k.s,k.c,k.e,k.r,p,q] at m
    linear_combination m
  · have m := h.r6
    simp only [value5,value6,flip] at m ⊢
    rw [k.d,k.c,k.s,k.r,p,q] at m
    linear_combination m
  · have m := h.r5
    simp only [value6,value5,flip] at m ⊢
    rw [k.d,k.c,k.s] at m
    linear_combination m
  · have m := h.r7
    simp only [head,extra,value7,flip] at m ⊢
    rw [k.d,k.s,k.c,k.e,k.r,p,q] at m
    linear_combination m
  · have m := h.r9
    simp only [valueA1,value8,valueB1,value9,flip] at m ⊢
    rw [k.d,k.c,k.s,k.r,p,q] at m
    linear_combination m/3
  · have m := h.r8
    simp only [valueB1,value9,valueA1,value8,flip] at m ⊢
    rw [k.d,k.c,k.s] at m
    linear_combination 3*m

#print axioms Test.normal
#print axioms Tangent.exchange
#print axioms Tangent.original

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
variable {K : Type} [Field K] [CharZero K]
variable {a b f g s r t n P Q X U D S R η : K}

theorem Test.unitP {p : K}
    (h : Test (flip a f ((t+1)/20) 1 t n p 0) X U D S R)
    (nz : a≠0 ∨ f≠0 ∨ n≠0 ∨ p≠0) : False := by
  apply Vertical.P.incompatible a f t X U D R S n p nz h.nz
  · have z := h.high
    simp only [head,extra,flip] at z
    linear_combination z/3
  · have z := h.first
    simp only [valueB0,flip] at z
    linear_combination z/3
  · have z := h.mixed
    simp only [head,extra,valueM0,flip] at z
    linear_combination z/24
  · have z := h.r4
    simp only [head,value4,flip] at z
    linear_combination z/27
  · have z := h.r6
    simp only [value6,flip] at z
    linear_combination z/3
  · have z := h.r5
    simp only [value5,flip] at z
    linear_combination z/3
  · have z := h.r7
    simp only [head,extra,value7,flip] at z
    linear_combination z/18
  · have z := h.r9
    simp only [valueB1,value9,flip] at z
    linear_combination z/9
  · have z := h.r8
    simp only [valueA1,value8,flip] at z
    linear_combination z/3

theorem Test.unitQ {p : K}
    (h : Test (flip a f ((t+1)/20) 1 t n 0 p) X U D S R)
    (nz : a≠0 ∨ f≠0 ∨ n≠0 ∨ p≠0) : False := by
  apply Vertical.Q.incompatible a f t X U D R S n p nz h.nz
  · have z := h.high
    simp only [head,extra,flip] at z
    linear_combination z/3
  · have z := h.first
    simp only [valueB0,flip] at z
    linear_combination z/3
  · have z := h.mixed
    simp only [head,extra,valueM0,flip] at z
    linear_combination z/24
  · have z := h.r4
    simp only [head,value4,flip] at z
    linear_combination z/27
  · have z := h.r6
    simp only [value6,flip] at z
    linear_combination z/3
  · have z := h.r5
    simp only [value5,flip] at z
    linear_combination z/3
  · have z := h.r7
    simp only [head,extra,value7,flip] at z
    linear_combination z/18
  · have z := h.r9
    simp only [valueB1,value9,flip] at z
    linear_combination z/9
  · have z := h.r8
    simp only [valueA1,value8,flip] at z
    linear_combination z/3

/-- The two homogeneous columns are separated. The nonzero coordinate
of the odd axis is g by the vertical equations, so we divide by g
before using the compensated minors. -/
theorem Test.reject (h : Test (flip a f b g t n P Q) X U D S R)
    (v : VerticalRows a f s b g r t n P Q η) (ax : Axes a f s b g r n P Q) : False := by
  have k := v.nonzero ax
  have e : (t+1)/20*g=b := by linear_combination -v.t0/20
  have j : Test (flip a f ((t+1)/20) 1 t (n/g) (P*g^2) Q) X U D (S/g) R := by
    apply Test.normal _ k
    rw [e,div_mul_cancel₀ n k,div_mul_cancel₀ S k]
    exact h
  have l := ax.other
  rcases mul_eq_zero.mp ax.separated with p|q
  · rw [p,zero_mul] at j
    apply j.unitQ
    simpa [p,v.s0,div_eq_zero_iff,k] using l
  rw [q] at j
  apply j.unitP
  simpa [q,v.s0,div_eq_zero_iff,k] using l

#print axioms Test.unitP
#print axioms Test.unitQ
#print axioms Test.reject
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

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

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "i" => primeToField (secondIdeal q)
local notation "r" => residue (secondDVR q)
local notation "v" => secondV q

theorem OcticFrame.Valid.vertical_impossible (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (t : secondDVR q)
    (ht : i t=μ^2*(Z).t) (hc : 1<v (μ^3*(Z).c))
    {X U D S R : secondK q}
    (k : Tangent (Sector.Point.map r (d.point t 0 1)) X U D S R) : False := by
  obtain ⟨j,_,_⟩ := h.center ho t ht hc
  obtain ⟨b,u⟩ := h.vertical_pair t ht hc
  rcases h.orient ho with ⟨p,q0,ax,_⟩|⟨p,ax,_⟩
  · exact (k.original j p q0).reject (b.direct u p q0) ax
  exact (k.exchange j p).reject (b.swapped u p) ax

#print axioms OcticFrame.Valid.vertical_impossible

end
end MultiplicationBudget.BReflection.Semilinear
