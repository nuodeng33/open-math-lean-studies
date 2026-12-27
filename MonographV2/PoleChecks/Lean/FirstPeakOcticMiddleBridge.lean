import FirstPeakOcticMiddleAdic
import FirstPeakOcticSectors

/-! The intermediate-constant ratio over a retained original prime. In either choice of maximal ratio, a solution of the projected system forces equality of the cubic and square valuations and the value −4/3 in the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open MF25.ReflectionSixthPacket.Chart
namespace Octic

open IsLocalRing PencilTwist
namespace Critical
open Residual Residual.Middle
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

def ratio (w : RowInput K) := w.t^3/w.c^2
def firstRatio (A : ValuationSubring K) (w : RowInput K) :=
  if A.valuation (ratio w)≤1 then red A (ratio w) else 1
def secondRatio (A : ValuationSubring K) (w : RowInput K) : ResidueField A :=
  if A.valuation (ratio w)≤1 then 1 else 0

omit [CharZero K] [Algebra PencilField K] in
theorem actual_ratios (w : RowInput K) (tc : A.valuation w.t<A.valuation w.c)
    (ct : A.valuation w.c<A.valuation w.t^2) :
    let π := w.t/w.c
    let δ := w.c/w.t^2
    let μ := if A.valuation π≤A.valuation δ then δ else π
    μ≠0 ∧ A.valuation μ<1 ∧ A.valuation μ=max (A.valuation π) (A.valuation δ) ∧
      red A (π/μ)=firstRatio A w ∧ red A (δ/μ)=secondRatio A w := by
  let v := A.valuation
  intro π δ μ
  have cp := (show 0≤v w.t from zero_le).trans_lt tc
  have cn := v.pos_iff.mp cp
  have tn : w.t≠0 := by
    intro z
    rw [z,map_zero,zero_pow (by decide)] at ct
    exact cp.not_gt ct
  have hn : π≠0 := div_ne_zero tn cn
  have dn : δ≠0 := div_ne_zero cn (pow_ne_zero _ tn)
  have k : π/δ=ratio w := by unfold π δ ratio;field_simp
  have sp : v π<1 := by rw [show π=w.t/w.c from rfl,map_div₀,div_lt_one₀ cp];exact tc
  have sd : v δ<1 := by
    change v (w.c/w.t^2)<1
    rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr (pow_ne_zero _ tn)),map_pow]
    exact ct
  have cmp : v (ratio w)≤1 ↔ v π≤v δ := by
    rw [←k,map_div₀,div_le_one₀ (v.pos_iff.mpr dn)]
  rcases le_or_gt (v π) (v δ) with m|m
  · have h : μ=δ := ite_eq_left m
    rw [h,max_eq_right m,k,div_self dn,red_one,firstRatio,secondRatio,
      ite_eq_left (cmp.mpr m),ite_eq_left (cmp.mpr m)]
    exact ⟨dn,sd,rfl,rfl,rfl⟩
  have h : μ=π := ite_eq_right m.not_ge
  have d0 : v (δ/π)<1 := by rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr hn)];exact m
  have n := mt cmp.mp m.not_ge
  rw [h,max_eq_left m.le,div_self hn,red_one,(reads.of_lt d0).2,
    firstRatio,secondRatio,ite_eq_right n,ite_eq_right n]
  exact ⟨hn,sp,rfl,rfl,rfl⟩

variable [CharZero (ResidueField A)]
theorem projected_ratio (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hd : (inputAt (original K σ) ρ).d=1) (P Q a b f g s r n e : ResidueField A)
    (hyp : let w := inputAt (original K σ) ρ
           let p := firstRatio A w
           let i := secondRatio A w
           Raw p i P Q a b f g s r n e ∧ Middle.Quotient i P Q a b f g s r n e ∧
           Axes a f s b g r n P Q) :
    let w := inputAt (original K σ) ρ
    A.valuation w.t^3=A.valuation w.c^2 ∧ red A (ratio w)= -4/3 ∧
      P=0 ∧ Q≠0 ∧ g≠0 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ g=2*r ∧ 3*n=4*Q*g ∧ e=0 := by
  intro w
  let v := A.valuation
  let p := firstRatio A w
  let i := secondRatio A w
  obtain ⟨lo,hi,k⟩ := hyp
  have domain : ((p=1 ∧ i=0) ∨ i=1) ∧ Middle.D p i≠0 := by
    rcases le_or_gt (v (ratio w)) 1 with h|h
    · have e : p=red A (ratio w) := ite_eq_left h
      have s : i=1 := ite_eq_left h
      rw [e,s]
      exact ⟨.inr rfl,determinant hs hf hd h⟩
    have e : p=1 := ite_eq_right h.not_ge
    have s : i=0 := ite_eq_right h.not_ge
    rw [e,s]
    exact ⟨.inl ⟨rfl,rfl⟩,by norm_num [Middle.D]⟩
  obtain ⟨unit,val,rest⟩ := projected lo hi k domain.1 domain.2
  have z : v (ratio w)≤1 := by
    by_contra h
    have e : i=0 := ite_eq_right h
    exact zero_ne_one (e.symm.trans unit)
  have t : red A (ratio w)= -4/3 := (show p=red A (ratio w) from ite_eq_left z).symm.trans val
  have m : v (ratio w)=1 := unit_read (reads.of_le z) (by rw [t];norm_num)
  have cn : w.c≠0 := by
    intro hc
    rw [ratio,hc,zero_pow (by decide),div_zero,map_zero] at m
    exact zero_ne_one m
  rw [ratio,map_div₀,map_pow,map_pow] at m
  exact ⟨(div_eq_one_iff_eq (pow_ne_zero _ (v.ne_zero_iff.mpr cn))).mp m,t,rest⟩

#print axioms actual_ratios
#print axioms projected_ratio
end Critical
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
