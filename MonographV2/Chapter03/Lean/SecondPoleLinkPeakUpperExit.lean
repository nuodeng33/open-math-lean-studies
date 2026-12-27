import SecondPoleLinkPeakUpperSecond
import SecondPoleLinkPeakExtraC0Terms1
import SecondPoleLinkPeakExtraD0Terms3
import SecondPoleLinkPeakExtraD1Terms1
import SecondPoleLinkPeakExtraCubicRemainder
import SecondPoleLinkPeakExtraResult
import SecondPoleLinkPeakWideCritical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem adjusted (v : Valuation K Γ) (μ x a f s u c l e m k : K) (A : Γ)
    (hx : v (μ*x)≤1) (hc : Decays v μ 3 A (c-m))
    (hl : Decays v μ 2 A l) (he : Decays v μ 1 A (e-k))
    (row : c+x*l+x^2*e+x^3*(-8*a)+f*u-x*s=0) :
    v (μ^3*(m+x^2*k+x^3*(-8*a)+f*u-x*s))<A := by
  have b : v (μ*x*(μ^2*l))<A := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt hl
  have d : v ((μ*x)^2*(μ^1*(e-k)))<A := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hx)).trans_lt he
  have h : μ^3*(m+x^2*k+x^3*(-8*a)+f*u-x*s)=
      -(μ^3*(c-m)+μ*x*(μ^2*l)+(μ*x)^2*(μ^1*(e-k))) := by
    linear_combination μ^3*row
  rw [h,v.map_neg]
  exact v.map_add_lt (v.map_add_lt hc b) d

variable {R : Type} [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R→+*K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a,i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

def secondPrimary (X α β F G D P Q : R) : R :=
  cubicPrimary X β G D Q+P*(-60*α^2*X^2+F^2)

include hv in
omit [IsLocalRing R] in
theorem first_lift [CharZero K] {μ A B x u s r : K} {y : Raw K} {Y T V W L P : ℕ→K}
    (h : Bounds v μ (v A) (v B) y) (k : Source y Y T V W P L) (a : A≠0)
    (rows : Equations y V W P L x u s r)
    (X α F S : R) (hX : i X=μ*x) (hα : i α=y.a/A)
    (hF : i F=μ*y.f/A) (hS : i S=μ^2*s/A) :
    v (i (cubicPrimary X α F S 0)+3*i F*(μ^2*u))<1 := by
  have hx : v (μ*x)≤1 := (hv _).mp ⟨X,hX⟩
  have e : Decays v μ 3 (v A) (c0 V P-0) := by rw [sub_zero];exact h.decays_c0 k
  have small := adjusted v μ x y.a y.f s u _ _ _ _ _ _ hx e
    (h.decays_c1 k) (h.decays_c2 k) rows.1
  have t : i (cubicPrimary X α F S 0)+3*i F*(μ^2*u)=
      3*(μ^3*(0+x^2*(5*y.f/3)+x^3*(-8*y.a)+y.f*u-x*s))/A := by
    unfold cubicPrimary
    simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero,hX,hα,hF,hS]
    field_simp
    ring
  have h3 : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scalar 3 (by decide)
  rw [t,map_div₀,div_lt_one₀ h.posA,map_mul,h3,one_mul]
  exact small

include hv in
omit [IsLocalRing R] in
theorem second_lift [CharZero K] {μ A B x u s r : K} {y : Raw K} {Y T V W L P : ℕ→K}
    (h : Bounds v μ (v A) (v B) y) (k : Source y Y T V W P L) (a : A≠0) (b : B≠0)
    (rows : Equations y V W P L x u s r)
    (X α β F G D M Q : R) (hX : i X=μ*x) (hα : i α=y.a/A) (hβ : i β=y.b/B)
    (hF : i F=μ*y.f/A) (hG : i G=μ*y.g/B) (hD : i D=μ^2*r/B)
    (hM : i M=μ*(-y.y 29/8)*A^2/B) (hQ : i Q=μ*(y.y 25-7*y.y 29*y.y 28/8)/B) :
    v (i (secondPrimary X α β F G D M Q)+3*i G*(μ^2*u))<1 := by
  have hx : v (μ*x)≤1 := (hv _).mp ⟨X,hX⟩
  have small := adjusted v μ x y.b y.g r u _ _ _ _ _ _ hx
    (h.decays_d0 k) (h.decays_d1 k) (h.decays_d2 k) rows.2
  let p := -y.y 29/8
  let q := y.y 25-7*y.y 29*y.y 28/8
  have t : i (secondPrimary X α β F G D M Q)+3*i G*(μ^2*u)=
      3*(μ^3*(p*y.f^2/3+x^2*(5*y.g/3-20*p*y.a^2-q/3)+x^3*(-8*y.b)+y.g*u-x*r))/B := by
    unfold secondPrimary cubicPrimary p q
    simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,hX,hα,hβ,hF,hG,hD,hM,hQ]
    field_simp
    ring
  have h3 : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scalar 3 (by decide)
  rw [t,map_div₀,div_lt_one₀ h.posB,map_mul,h3,one_mul]
  exact small

include hi hv in
theorem read_pair [CharZero (IsLocalRing.ResidueField R)]
    (X α β F G S D M Q U : R)
    (e : v (i (cubicPrimary X α F S 0)+3*i F*i U)<1)
    (o : v (i (secondPrimary X α β F G D M Q)+3*i G*i U)<1) :
    Extra.Quotients (ρ β) (ρ α) (ρ G) (ρ F) (ρ D) (ρ S) (ρ M) (ρ Q) (ρ X) (ρ U) := by
  have a := cubic_residue v i hi hv _ _ _ _ _ _ e
  have b : ρ (secondPrimary X α β F G D M Q+3*G*U)=0 := by
    apply strict_zero v i hi hv
    rwa [map_add,map_mul,map_mul,map_ofNat]
  unfold secondPrimary cubicPrimary at b
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] at b
  constructor
  · linear_combination b/3
  rw [map_zero] at a
  linear_combination a

#print axioms adjusted
#print axioms secondPrimary
#print axioms first_lift
#print axioms second_lift
#print axioms read_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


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

namespace SecondWide
variable {q : SecondActualPrime} (d : SecondWide q)

local notation "R" => secondDVR q
local notation "r" => IsLocalRing.residue R
local notation "i" => primeToField (secondIdeal q)

theorem live_first (h : d.Valid) (k : d.Lower) : r (d.a 1)≠0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨j,n⟩,_⟩ := h
  unfold Lower at k
  intro f
  have h₆ := k.row6
  have h₉ := k.row9
  rw [f] at h₆
  have s : r (d.a 2)=0 := by linear_combination h₆/2
  rw [s,f] at h₉
  have b : r (d.a 0)=0 := by linear_combination -h₉/8
  apply n
  fin_cases j
  · exact b
  · exact f
  exact s

theorem upper_of_lower (h : d.Valid) (k : d.Lower) : d.Upper := by
  intro q1 X hX
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have live := d.live_first h k
  have bound := d.upper_bounds h
  obtain ⟨_,a,b,_,_,_,rate,_,_,_,_,_,_,_,_,ea,_,eb,_⟩ := h
  have e : d.μ=z.c/z.t^2 := by
    rcases rate with t|t
    · exact t.1
    exact (zero_ne_one (t.2.2.symm.trans q1)).elim
  have hS : i (d.a 2)=d.μ^2*z.s/d.A := by
    have g : i (d.a 2)=d.μ*(z.c/z.t^2)*z.s/d.A := ea 2
    rwa [←e,←sq] at g
  have hR : i (d.b 2)=d.μ^2*u.r/d.B := by
    have g : i (d.b 2)=d.μ*(z.c/z.t^2)*u.r/d.B := eb 2
    rwa [←e,←sq] at g
  have h3 : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  have t := SecondPole.Upper.first_lift v i hv bound second_upper_source a second_upper_original
    X (d.a 0) (d.a 1) (d.a 2) hX (ea 0) (ea 1) hS
  have o := SecondPole.Upper.second_lift v i hv bound second_upper_source a b second_upper_original
    X (d.a 0) (d.b 0) (d.a 1) (d.b 1) (d.b 2) (d.b 3) (d.b 4)
    hX (ea 0) (eb 0) (ea 1) (eb 1) hR (eb 3) (eb 4)
  have hu : v (d.μ^2*z.u)≤1 := cubic_integral v i hi hv _ _ _ _ _ _ h3 live t
  obtain ⟨U,hU⟩ := (hv _).mpr hu
  refine ⟨U,hU,?_⟩
  apply SecondPole.Upper.read_pair v i hi hv X (d.a 0) (d.b 0) (d.a 1) (d.b 1)
    (d.a 2) (d.b 2) (d.b 3) (d.b 4) U
  · rw [hU]
    exact t
  rw [hU]
  exact o

theorem critical_of_lower (h : d.Valid) (k : d.Lower) : d.Center :=
  d.center h k (d.upper_of_lower h k)

#print axioms live_first
#print axioms upper_of_lower
#print axioms critical_of_lower
end SecondWide

end
end MultiplicationBudget.BReflection.Semilinear
