import SecondPoleLinkPeakEightAffine
import SecondPoleLinkPeakExtraOcticSlopes
import FirstPeakOcticSmallEnd
import SecondPoleLinkPeakExtraAlphaPoint
import SecondPoleLinkPeakEightAlpha

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

variable {R : Type} [CommRing R] [IsLocalRing R] [CharZero K]
  (i : R →+* K) (hi : Function.Injective i) (hv : ∀ y, (∃ a, i a=y) ↔ v y≤1)
local notation "ρ" => IsLocalRing.residue R

structure Slopes {E : Type} [CommRing E] (z o : Point E) : Prop where
  e4 : value4 o=value4 z
  e5 : value5 o=value5 z
  e6 : value6 o=value6 z
  e7 : value7 o=value7 z
  e8 : value8 o=value8 z
  e9 : value9 o=value9 z
  e10 : value10 o=value10 z

include hi hv in
theorem slope_specialize {A B t c s r g : K} (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (ai : v A≤I) (bj : v B≤J)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1)
    (z o : Point R) (ez : Point.map i z=sample x μ t 0 s r A B)
    (eo : Point.map i o=sample x μ t g s r A B) :
    Slopes (Point.map ρ z) (Point.map ρ o) := by
  constructor
  · rw [←map4,←map4,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map4,map4,eo,ez]
    apply slope4 ha hb k0 k1 ab d l h b0 b1 hc hg
    rw [←ez,←map4]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map5,←map5,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map5,map5,eo,ez]
    apply slope5 ha hb k0 k1 ab bj d l h b0 b1 hc hg
    rw [←ez,←map5]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map6,←map6,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map6,map6,eo,ez]
    apply slope6 ha hb k0 k1 ab ai d l h b0 b1 hc hg
    rw [←ez,←map6]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map7,←map7,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map7,map7,eo,ez]
    apply slope7 ha hb k0 k1 ab d l h b0 b1 hc hg
    rw [←ez,←map7]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map8,←map8,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map8,map8,eo,ez]
    apply slope8 ha hb k0 k1 ab bj d a l h b0 b1 hc hg
    rw [←ez,←map8]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map9,←map9,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map9,map9,eo,ez]
    apply slope9 ha hb k0 k1 ab ai d a l h b0 b1 hc hg
    rw [←ez,←map9]
    exact (hv _).mp ⟨_,rfl⟩
  · rw [←map10,←map10,←sub_eq_zero,←map_sub]
    apply strict_zero v i hi hv
    rw [map_sub,map10,map10,eo,ez]
    apply slope10 ha hb k0 k1 ab d a l h b0 b1 hc hg
    rw [←ez,←map10]
    exact (hv _).mp ⟨_,rfl⟩

#print axioms Slopes
#print axioms slope_specialize
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightSlopes1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightSlopes2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightSlopes3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightSlopes4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightSlopes5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightSlopes6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightSlopes7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightSlopes8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightSlopes9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem OcticFrame.Valid.slopes {q : SecondActualPrime} {d : OcticFrame q}
    {μ : PencilSource} (h : d.Valid μ μ) (eq : μ*secondOriginalEvenRow.d=1)
    (t : secondDVR q) (ht : primeToField (secondIdeal q) t=μ^2*secondOriginalEvenRow.t)
    (hc : 1<secondV q (μ^3*secondOriginalEvenRow.c)) :
    let r := IsLocalRing.residue (secondDVR q)
    Sector.Slopes (Sector.Point.map r (d.point t 0 1)) (Sector.Point.map r (d.point t 1 1)) := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ y, (∃ a, i a=y) ↔ v y≤1 := second_scalar_local_iff q
  let g := (μ^3)⁻¹
  have hg : μ^3*g=1 := mul_inv_cancel₀ (pow_ne_zero _ h.scale.nonzero)
  have z : i 0=μ^3*0 := by rw [map_zero,mul_zero]
  have o : i 1=μ^3*g := by rw [map_one,hg]
  have hd : i 1=μ*secondOriginalEvenRow.d := by rw [map_one,eq]
  have bt := (hv _).mp ⟨t,ht⟩
  obtain ⟨b0,l,a⟩ := h.low bt ((hv _).mp ⟨0,z⟩)
  obtain ⟨b1,_,_⟩ := h.low bt ((hv _).mp ⟨1,o⟩)
  obtain ⟨ab,k⟩ := h.data
  exact Sector.slope_specialize i hi hv h.na h.nb (h.radius t 0 ht z) (h.radius t 1 ht o)
    ab (le_max_left _ _) (le_max_right _ _) second_octic_lower a l k b0 b1 hc hg
    _ _ (h.point t 0 1 ht z hd) (h.point t 1 1 ht o hd)

#print axioms OcticFrame.Valid.slopes

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K] {w : Point K}


def atC (w : Point K) (c : K) := {w with c:=c}

structure VerticalRows (a f s b g r t n P Q η : K) : Prop where
  zero : η=0
  s0 : s=0
  r0 : r=0
  t0 : 20*b=(t+1)*g
  mid : H a b n-2*f*g/3+2*T b P Q=0
  low : 40*a-2*f*(t+1)+60*b^2*P-g^2*P/3+Q=0
  high : 240*a*b*t-600*a*b-6*a*g*t+34*a*g-6*b*f*t+34*b*f-2*f*g+
    2*t*n-5*n/3+(40*b^3*t-380*b^3+40*b^2*g-b*g^2)*P+(2*b*t-9*b+2*g/3)*Q=0

#print axioms atC
#print axioms VerticalRows

theorem Slopes.direct (h : Slopes (atC w 0) (atC w 1))
    (hd : w.d=1) (p : w.P=0) (q : w.Q=0) : VerticalRows w.a w.f w.s w.b w.g w.r w.t w.n 0 w.L w.e := by
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := h
  simp only [value4,atC] at k4
  simp only [value5,atC] at k5
  simp only [value6,atC] at k6
  simp only [value7,atC] at k7
  simp only [value8,atC] at k8
  simp only [value9,atC] at k9
  simp only [value10,atC] at k10
  have e : w.e=0 := by linear_combination -k4/9
  have s : w.s=0 := by linear_combination k5/6
  have r : w.r=0 := by linear_combination k6/6
  simp only [s,r,e,hd,p,q] at k7 k8 k9 k10
  refine ⟨e,s,r,?_,?_,?_,?_⟩
  · linear_combination k9/18
  · unfold H T
    linear_combination k7/18
  · linear_combination k8/3
  linear_combination k10/6

#print axioms Slopes.direct

theorem Slopes.swapped (h : Slopes (atC w 0) (atC w 1))
    (hd : w.d=1) (l : w.L=0) : VerticalRows w.b w.g w.r w.a w.f w.s w.t w.n w.P w.Q w.e := by
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := h
  simp only [value4,atC] at k4
  simp only [value5,atC] at k5
  simp only [value6,atC] at k6
  simp only [value7,atC] at k7
  simp only [value8,atC] at k8
  simp only [value9,atC] at k9
  simp only [value10,atC] at k10
  have e : w.e=0 := by linear_combination -k4/9
  have s : w.s=0 := by linear_combination k5/6
  have r : w.r=0 := by linear_combination k6/6
  simp only [s,r,e,hd,l] at k7 k8 k9 k10
  refine ⟨e,r,s,?_,?_,?_,?_⟩
  · linear_combination k8/6
  · unfold H T
    linear_combination k7/18
  · linear_combination k9/9
  linear_combination k10/6

#print axioms Slopes.swapped

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K]


variable {a f s b g r t n P Q η x u v : K}
    (h : VerticalRows a f s b g r t n P Q η) (ax : Axes a f s b g r n P Q)

include h ax

theorem VerticalRows.nonzero : g≠0 := by
  intro e
  have k := h.t0
  have z : b=0 := by linear_combination (k+(t+1)*e)/20
  have o := ax.odd
  simp [z,e,h.r0] at o

theorem VerticalRows.reject (z : H a b n=0) (y : T b P Q=0) : False := by
  have g0 := h.nonzero ax
  have f0 : f=0 := by
    apply mul_right_cancel₀ g0
    linear_combination -3*(h.mid-z-2*y)/2
  have low := h.low
  have pair := ax.separated
  rw [f0] at low
  obtain ⟨p,q⟩ : P=0 ∧ Q=0 := by
    by_cases hb : b=0
    · have n0 : n=0 := by simpa [H,hb] using z
      have t0 : t= -1 := by
        apply mul_right_cancel₀ g0
        linear_combination -h.t0+20*hb
      have j := h.high
      rw [hb,n0,t0,f0] at j
      rw [hb] at low
      have p0 : g^2*P=Q := by
        apply mul_right_cancel₀ g0
        linear_combination 3*j-3*g*low
      have u0 : Q=0 := by
        rcases mul_eq_zero.mp pair with k|k
        · rw [k,mul_zero] at p0
          exact p0.symm
        exact k
      exact ⟨(mul_eq_zero.mp (p0.trans u0)).resolve_left (pow_ne_zero 2 g0),u0⟩
    exact columns hb pair y
  rw [p,q] at low
  have a0 : a=0 := by linear_combination low/40
  have n0 : n=0 := by simpa [H,a0] using z
  have o := ax.other
  simp [a0,f0,h.s0,p,q,n0] at o

theorem VerticalRows.no_pole (k : Alpha.Top a b f g n P Q)
    (e : η= -6*T b P Q) : False :=
  h.reject ax k.1 (by linear_combination (e-h.zero)/6)

theorem VerticalRows.center (e : η=x*H a b n)
    (head : -H a b n*(x^2+6*x+6)/6+2*f*g/3-(x+2)*T b P Q=0) : x=0 := by
  by_contra k
  have z : H a b n=0 := (mul_eq_zero.mp (e.symm.trans h.zero)).resolve_left k
  apply h.reject ax z
  apply mul_left_cancel₀ k
  linear_combination -head-h.mid-(x^2+6*x)*z/6

theorem VerticalRows.coupled (unit : v=1 ∨ u=1 ∧ v=0)
    (top : v*(6*g-120*b)+u*(3*g)=0) : v=1 ∧ u=2*t := by
  have g0 := h.nonzero ax
  rcases unit with k|⟨j,k⟩
  · subst v
    refine ⟨rfl,?_⟩
    apply mul_right_cancel₀ g0
    linear_combination top/3+2*h.t0
  subst u v
  exact (g0 (by linear_combination top/3)).elim

#print axioms VerticalRows.nonzero
#print axioms VerticalRows.reject
#print axioms VerticalRows.no_pole
#print axioms VerticalRows.center
#print axioms VerticalRows.coupled
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightVerticalMark1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightVerticalMark2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightVerticalMark3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightVerticalMark4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightVerticalMark5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightVerticalMark6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightVerticalMark7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightVerticalMark8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightVerticalMark9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing

variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "i" => primeToField (secondIdeal q)
local notation "r" => residue (secondDVR q)
local notation "v" => secondV q
local notation "ω" => Sector.Point.map r

theorem OcticFrame.Valid.vertical_pair (h : d.Valid μ μ)
    (t : secondDVR q) (ht : i t=μ^2*(Z).t) (hc : 1<v (μ^3*(Z).c)) :
    let w := ω (d.point t 0 1)
    Sector.Slopes (Sector.atC w 0) (Sector.atC w 1) ∧ w.d=1 := by
  have k := h.slopes (inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1) t ht hc
  refine ⟨?_,map_one _⟩
  simpa only [Sector.Point.map,OcticFrame.point,Sector.atC,map_zero,map_one] using k

theorem OcticFrame.Valid.vertical_bound (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (t : secondDVR q) (ht : i t=μ^2*(Z).t)
    (hc : 1<v (μ^3*(Z).c)) : v (μ*(Z).x)≤1 := by
  obtain ⟨k,unit⟩ := h.vertical_pair t ht hc
  by_contra! pole
  rcases h.alpha_chart ho pole with ⟨p,l,ax,top,e⟩|⟨p,ax,top,e⟩
  · exact (k.direct unit p l).no_pole ax top e
  exact (k.swapped unit p).no_pole ax top e

theorem OcticFrame.Valid.vertical_mark (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (t : secondDVR q) (ht : i t=μ^2*(Z).t)
    (hc : 1<v (μ^3*(Z).c)) :
    ∃ X U : secondDVR q, i X=μ*(Z).x ∧ i U=μ^2*(Z).u ∧ r X=0 ∧ r U=2*r t ∧
      d.even 2=0 ∧ d.odd 2=0 ∧ d.odd 6=0 ∧
      (d.even 1≠0 ∨ d.odd 1≠0) := by
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ y, (∃ a, i a=y) ↔ v y≤1 := second_scalar_local_iff q
  have eq := inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1
  obtain ⟨k,unit⟩ := h.vertical_pair t ht hc
  rcases h.unit_head with ⟨e,_⟩|⟨X,hX,e,h0⟩
  · exact (e.not_ge (h.vertical_bound ho t ht hc)).elim
  obtain ⟨U,V,b,c⟩ := Sector.projective v i hi hv (μ^2*(Z).u)
  have proj : r V=1 ∨ r U=1 ∧ r V=0 := by
    rcases c with m|⟨m,n⟩
    · exact Or.inl (by rw [m,map_one])
    exact Or.inr ⟨by rw [m,map_one],n⟩
  have back (m : r V=1) : i U=μ^2*(Z).u := by
    rcases c with b0|⟨_,n⟩
    · rw [b,b0,map_one,one_mul]
    exact (zero_ne_one (n.symm.trans m)).elim
  have z : i 0=μ^3*0 := by rw [map_zero,mul_zero]
  have init := h.initial eq t 0 X U V ht z hX b
  rw [map_one] at h0
  rcases h.orient ho with ⟨p,q0,ax,y,a,_⟩|⟨p,ax,y,a,_⟩
  · have l := k.direct unit p q0
    rw [y] at e
    rw [y,a] at h0
    have x0 : r X=0 := l.center ax e (by
      change -MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.H (d.even 0) (d.odd 0) (d.odd 5)*((r X)^2+6*r X+6)/6+2*d.even 1*d.odd 1/3-(r X+2)*MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.T (d.odd 0) 0 (d.even 3)=0
      linear_combination (norm := (simp only [OcticFrame.even,OcticFrame.odd];ring)) h0)
    have j := init.b
    simp only [Sector.valueB0,Sector.Point.map,OcticFrame.point,map_one,x0,
      show r (d.b 3)=0 from p,show r (d.b 4)=0 from q0] at j
    obtain ⟨v0,u0⟩ := l.coupled ax proj (by
      simp only [Sector.Point.map,OcticFrame.point]
      linear_combination j)
    exact ⟨X,U,hX,back v0,x0,u0,l.s0,l.r0,l.zero,Or.inr (l.nonzero ax)⟩
  have l := k.swapped unit p
  rw [y] at e
  rw [y,a] at h0
  have x0 : r X=0 := l.center ax e (by
    change -MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.H (d.odd 0) (d.even 0) (d.odd 5)*((r X)^2+6*r X+6)/6+2*d.odd 1*d.even 1/3-(r X+2)*MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.T (d.even 0) (d.odd 3) (d.odd 4)=0
    linear_combination (norm := (simp only [OcticFrame.even,OcticFrame.odd];ring)) h0)
  have j := init.a
  simp only [Sector.valueA0,Sector.Point.map,OcticFrame.point,map_one,x0,
    show r (d.a 3)=0 from p] at j
  obtain ⟨v0,u0⟩ := l.coupled ax proj (by
    simp only [Sector.Point.map,OcticFrame.point]
    linear_combination j)
  exact ⟨X,U,hX,back v0,x0,u0,l.r0,l.s0,l.zero,Or.inl (l.nonzero ax)⟩

#print axioms OcticFrame.Valid.vertical_pair
#print axioms OcticFrame.Valid.vertical_bound
#print axioms OcticFrame.Valid.vertical_mark

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 32000
variable {K : Type} [Field K]

def head (w : Point K) := 120*w.a*w.b+w.n
def extra (w : Point K) := w.a*w.Q+20*w.a^3*w.P+w.b*w.L

structure Center (w : Point K) : Prop where
  d : w.d=1
  c : w.c=0
  s : w.s=0
  r : w.r=0
  e : w.e=0
  high : -3*head w+2*w.f*w.g-6*extra w=0
  initial : Initial w 0 (2*w.t) 1

/-- Five normalized displacements. Nonvanishing of the tuple, rather
than any fixed entry, is imposed before applying the paired equations. -/
structure Tangent (w : Point K) (X U D S R : K) : Prop where
  live : ¬(X=0 ∧ U=0 ∧ D=0 ∧ S=0 ∧ R=0)
  r4 : -9*X*head w+D*value4 w=0
  r5 : 6*S+D*value5 w=0
  r6 : 6*R+D*value6 w=0
  r7 : -6*X*head w-18*X*extra w-72*(w.a*R+w.b*S)+D*value7 w=0
  r8 : X*valueA1 w+3*w.f*U-12*S+D*value8 w=0
  r9 : 3*X*valueB1 w+9*w.g*U-36*R-36*w.P*w.a*S+D*value9 w=0

theorem Tangent.active [CharZero K] {w : Point K} {X U D S R : K}
    (k : Tangent w X U D S R) : X≠0 ∨ U≠0 ∨ D≠0 := by
  by_contra! e
  obtain ⟨x,y,z⟩ := e
  have hs := k.r5
  have hr := k.r6
  rw [z] at hs hr
  exact k.live ⟨x,y,z,by linear_combination hs/6,by linear_combination hr/6⟩

#print axioms head
#print axioms extra
#print axioms Center
#print axioms Tangent
#print axioms Tangent.active
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightTangent1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTangent2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTangent3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightTangent4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightTangent5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightTangent6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightTangent7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightTangent8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightTangent9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime}
local notation "Z" => secondOriginalEvenRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "i" => primeToField (secondIdeal q)
local notation "r" => residue (secondDVR q)
local notation "v" => secondV q

theorem OcticFrame.Valid.center {d : OcticFrame q} (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (t : secondDVR q) (ht : i t=μ^2*(Z).t)
    (hc : 1<v (μ^3*(Z).c)) :
    let w := Sector.Point.map r (d.point t 0 1)
    Center w ∧ (w.f≠0 ∨ w.g≠0) ∧
      ∃ X U : secondDVR q, i X=μ*(Z).x ∧ i U=μ^2*(Z).u ∧ r X=0 ∧ r U=2*r t := by
  obtain ⟨X,U,hX,hU,x0,u0,s0,r0,e0,f⟩ := h.vertical_mark ho t ht hc
  have eq := inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1
  have z : i 0=μ^3*0 := by rw [map_zero,mul_zero]
  have j := h.initial eq t 0 X U 1 ht z hX (by rw [map_one,one_mul,hU])
  dsimp only at j
  rw [x0,u0,map_one] at j
  refine ⟨⟨map_one _,map_zero _,s0,r0,e0,?_,j⟩,f,X,U,hX,hU,x0,u0⟩
  rcases h.unit_head with ⟨p,_⟩|⟨X',e,_,b⟩
  · exact (p.not_ge (h.vertical_bound ho t ht hc)).elim
  have a : X'=X := primeToField_injective (secondIdeal q) (e.trans hX.symm)
  rw [a,x0,map_one] at b
  simp only [OcticFrame.topH,OcticFrame.topT,map_add,map_mul,map_pow,map_ofNat] at b
  simp only [Sector.head,Sector.extra,Sector.Point.map,OcticFrame.point]
  linear_combination 3*b

#print axioms OcticFrame.Valid.center

end
end MultiplicationBudget.BReflection.Semilinear
