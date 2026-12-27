import SecondPoleLinkPeakPolarPhysical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakOuter (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]
variable [Algebra PencilField K]
namespace Physical
variable {A : ValuationSubring K} {ρ B : K} {y : Fin 31→K} {w : RowInput (DualNumber K)}
    (h : Physical A y ρ B w)
include h
variable (hc : CenteredAtZero A.valuation)
include hc

theorem position_small (i : Fin 9) : A.valuation (position ρ B y w i)<1 := by
  have y30 : A.valuation (Labels.ratios y 30)≤1 := h.ratio_bound 30
  have n : A.valuation (Labels.ratios y 27)≤1 := h.ratio_bound 27
  have t : A.valuation (pivot ρ (Labels.ratios y))<1 := by
    rw [pivot,two_mul]
    exact Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le h.small (by decide))
      (A.valuation.map_sub_le (A.valuation.map_add_le y30 y30) n)
  refine A.valuation.map_sub_lt (h.low i) (Six.small_times _ t ?_)
  have u (k : ℕ) (ne : k≠0) : A.valuation (1/(k:K))≤1 := by
    have m := hc.integer_unit k ne
    rw [map_div₀,map_one,m,div_one]
  have z : A.valuation 0≤1 := by rw [map_zero];exact zero_le
  fin_cases i
  · simpa using u 3 (by decide)
  · exact z
  · exact z
  · exact z
  · exact z
  · exact z
  · simpa using u 18 (by decide)
  · simpa using u 9 (by decide)
  exact z


#print axioms position_small

theorem outer {z : K} (hz : A.valuation ρ≤A.valuation z) (lt : A.valuation z<1)
    (x : Fin 9 → A) (e : Lift.Reduction.Represents A.subtype grades (position ρ B y w) z x) :
    ∀ i, IsLocalRing.residue A (x i)=0 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A z lt.le
  have eq : (a:K)*((1:A):K)=z := mul_one z
  have r : Spans ρ B y w ((a:K)*((1:A):K))
      (depth .outer .outer (a:K) ((1:A):K)) (slope .outer .outer (a:K) ((1:A):K))
      (A.subtype ∘ x) := by
    change Spans ρ B y w (z*1) (z^1*1^1) (z^3*1^3) _
    simp only [pow_one,one_pow,mul_one]
    intro i
    have g : rates z z (z^3) i=z^grades i := by
      fin_cases i <;> first | rfl | exact (pow_one _).symm
    rw [g]
    exact e i
  obtain ⟨k,hk,f⟩ := witness h .outer .outer a 1 lt (by rw [eq];exact hz) x r
  have m : allZero (IsLocalRing.residue A ∘ k) := angular_outer_result hk
  rw [f] at m
  obtain ⟨p,q,d,s,g,l,t,u,b⟩ := m
  intro j
  fin_cases j
  · exact p
  · exact q
  · exact d
  · exact s
  · exact g
  · exact l
  · exact t
  · exact u
  exact b

theorem outer_strict [IsAlgClosed K] :
    ∀ i, A.valuation (position ρ B y w i)<A.valuation ρ^grades i := by
  obtain ⟨x,e⟩ := (reduction A).force grades positive (position ρ B y w) (position_small h hc)
    ρ h.scale (fun _ ge lt u r => outer h hc ge.le lt u r)
  have q := outer h hc le_rfl h.small x e
  intro i
  rw [e i,map_mul,map_pow]
  exact mul_lt_of_lt_one_right (pow_pos (A.valuation.pos_iff.mpr h.scale) _)
    (((reduction A).kernel _).mpr (q i))

#print axioms outer
#print axioms outer_strict
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
local instance localPeakBands (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MF25.ReflectionSixthPacket
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open FiniteLayer
open JetFinite
variable {K : Type} [Field K] [CharZero K]
namespace Physical
variable {A : ValuationSubring K} {ρ B : K} {y : Fin 31→K} {w : RowInput (DualNumber K)}
    (h : Physical A y ρ B w)
include h
variable [CharZero (ResidueField A)] (gen : Generic (red A ∘ Labels.ratios y))
include gen

theorem along [Algebra ℚ A] (s t : Side) (u v : A)
    (hu : A.valuation (u:K)<1) (e : (u:K)*(v:K)=ρ)
    (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (depth s t (u:K) (v:K)) (slope s t (u:K) (v:K)) (A.subtype ∘ x)) :
    ∃ k : ℕ → A,
      AngularWitness (rat A.subtype) (rat (IsLocalRing.residue A)) s t u v k w.c.fst ∧
      linearForm (IsLocalRing.residue A (k 11)) (IsLocalRing.residue A (k 12)) (IsLocalRing.residue A (k 13)) (IsLocalRing.residue A (k 14))≠0 ∧
      IsLocalRing.residue A ∘ k=code (IsLocalRing.residue A ∘ x) (red A ∘ Labels.ratios y) 0 := by
  obtain ⟨k,r,m⟩ := witness h s t u v hu (by rw [e]) x (by rw [e];exact hx)
  have tag : atScale (Labels.ratios y) ρ ρ=Labels.ratios y := by
    funext i
    rw [atScale,div_self h.scale,one_pow,one_mul]
  rw [e,tag] at m
  refine ⟨k,r,?_,m⟩
  change linearForm ((IsLocalRing.residue A ∘ k) 11) ((IsLocalRing.residue A ∘ k) 12)
    ((IsLocalRing.residue A ∘ k) 13) ((IsLocalRing.residue A ∘ k) 14)≠0
  rw [m]
  exact gen.linear

variable [Algebra PencilField K] (hc : CenteredAtZero A.valuation)
include hc

theorem band_zero {δ u v : K} {s t : Side} (p : Band A.valuation ρ δ s t u v)
    (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (depth s t u v) (slope s t u v) (A.subtype ∘ x)) :
    ∀ i, i≠1 ∨ A.valuation ρ^2<A.valuation δ → IsLocalRing.residue A (x i)=0 := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ p.top.le
  let b := liftTo A _ p.lower
  obtain ⟨k,r,l,m⟩ := along h gen s t a b p.top p.physical x hx
  have zero : A.valuation v<1 → IsLocalRing.residue A b=0 := ((reduction A).kernel b).mp
  have id : v=1 → b=1 := fun e => Subtype.ext e
  have pair : vanishing (IsLocalRing.residue A ∘ k) ∧
      (A.valuation ρ^2<A.valuation δ → IsLocalRing.residue A (k 2)=0) := by
    rcases p.choice with ⟨rfl,rfl,j⟩|⟨rfl,rfl,j,f⟩
    · rcases j with j|⟨j,f⟩
      · obtain ⟨o,d⟩ := angular_first_band r true (zero j) l
        exact ⟨o,fun _ => d rfl⟩
      exact ⟨(angular_first_band r false (by change IsLocalRing.residue A b=1;rw [id j,map_one]) l).1,fun z => (f.not_gt z).elim⟩
    rcases j with j|j
    · exact ⟨angular_second_band r (zero j) l,fun z => (f.not_gt z).elim⟩
    rw [id j] at r
    have eta : (IsLocalRing.residue A ∘ k) 16=0 := by rw [m];rfl
    have rel := angular_final_band r eta l
    have tag : rat (IsLocalRing.residue A) ∘ k=code (IsLocalRing.residue A ∘ x) (red A ∘ Labels.ratios y) 0 := m
    exact (gen.excluded (IsLocalRing.residue A ∘ x) ((congrArg relation tag).symm.trans rel)).elim

  change vanishing (IsLocalRing.residue A ∘ k) ∧
    (A.valuation ρ^2<A.valuation δ → (IsLocalRing.residue A ∘ k) 2=0) at pair
  rw [m] at pair
  obtain ⟨⟨z,d,f,g,n,o,q,j⟩,y⟩ := pair
  intro i hi
  fin_cases i
  · exact z
  · exact y (hi.resolve_left (not_not.mpr rfl))
  · exact d
  · exact f
  · exact g
  · exact n
  · exact o
  · exact q
  exact j

theorem no_terminal (x : Fin 9 → A)
    (hx : Spans ρ B y w ρ (ρ^4) (ρ^6) (A.subtype ∘ x)) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A _ h.small.le
  obtain ⟨k,r,l,m⟩ := along h gen .inner .meeting a 1 h.small (mul_one _) x
    (by change Spans ρ B y w ρ (ρ^4*1^2) (ρ^6*1^6) _;rw [one_pow,one_pow,mul_one,mul_one];exact hx)
  have eta : (IsLocalRing.residue A ∘ k) 16=0 := by rw [m];rfl
  have rel := angular_final_band r eta l
  have tag : rat (IsLocalRing.residue A) ∘ k=code (IsLocalRing.residue A ∘ x) (red A ∘ Labels.ratios y) 0 := m
  exact gen.excluded (IsLocalRing.residue A ∘ x) ((congrArg relation tag).symm.trans rel)

#print axioms along
#print axioms band_zero
#print axioms no_terminal

theorem smaller [IsAlgClosed K] {δ : K}
    (lo : A.valuation (ρ^4)<A.valuation δ) (x : Fin 9 → A)
    (e : Lift.Reduction.Represents A.subtype grades (masked A.valuation ρ (position ρ B y w)) δ x)
    (i : Fin 9) : IsLocalRing.residue A (x i)=0 := by
  have dp : 0<A.valuation δ := zero_le.trans_lt lo
  have below (j : Fin 9) :
      A.valuation (masked A.valuation ρ (position ρ B y w) j)≤A.valuation δ^grades j := by
    rw [e j,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x j))
  apply ((reduction A).kernel _).mp
  apply (mul_lt_mul_iff_right₀ (pow_pos dp (grades i))).mp
  rw [mul_one,←map_pow,←map_mul,←e i,map_pow]
  by_cases m : included A.valuation ρ (position ρ B y w) i
  swap
  · rw [masked,ite_eq_right m,map_zero]
    exact pow_pos dp _
  rw [masked,ite_eq_left m]
  have first := outer_strict h hc
  rcases le_or_gt (A.valuation ρ) (A.valuation δ) with large|small
  · exact (first i).trans_le (pow_le_pow_left₀ zero_le large _)
  rw [map_pow] at lo
  obtain ⟨s,t,u,v,r⟩ := pick_band A.valuation ρ δ h.scale h.small lo.le small
  obtain ⟨y,rep⟩ := realize (A:=A) (position ρ B y w) r.size r.ninth h.scale
    (A.valuation.pos_iff.mp dp) (cover (first 4) below)
  have active : i≠1 ∨ A.valuation ρ^2<A.valuation δ := by
    by_cases z : i=1
    swap
    · exact Or.inl z
    right
    have q := below i
    rw [masked,ite_eq_left m] at q
    have lt := (m.2 z).trans_le q
    subst i
    by_contra! h'
    apply lt.not_ge
    change A.valuation δ^3≤_
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le h' _
  have van := band_zero h gen hc r y rep i active
  have k : quota (A.valuation ρ) (A.valuation δ) i=A.valuation δ^grades i := by
    rw [quota,ite_eq_right m.1]
    by_cases a : i=1
    swap
    · rw [ite_eq_right a]
    have lt := active.resolve_left (not_not.mpr a)
    have g : A.valuation ρ^6≤A.valuation δ^3 := by
      rw [show (6:ℕ)=2*3 from rfl,pow_mul]
      exact pow_le_pow_left₀ zero_le lt.le _
    rw [ite_eq_left a,max_eq_left g,a]
    rfl
  rw [rep i,map_mul,quota_eq _ _ _ _ r.size r.ninth,k]
  exact mul_lt_of_lt_one_right (pow_pos dp _) (((reduction A).kernel _).mpr van)

#print axioms smaller

theorem forbidden [IsAlgClosed K] : False := by
  have small (i : Fin 9) : A.valuation (masked A.valuation ρ (position ρ B y w) i)<1 := by
    rw [masked]
    split
    · exact position_small h hc i
    rw [map_zero]
    exact zero_lt_one
  obtain ⟨x,e⟩ := (reduction A).force grades positive (masked A.valuation ρ (position ρ B y w))
    small (ρ^4) (pow_ne_zero _ h.scale) (fun _ lo _ => smaller h gen hc lo)
  have bound (i : Fin 9) :
      A.valuation (masked A.valuation ρ (position ρ B y w) i)≤A.valuation (ρ^4)^grades i := by
    rw [e i,map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le (A.valuation_le_one (x i))
  have b : A.valuation (ρ^6)=max (A.valuation (ρ^4)^3) (A.valuation ρ^6) := by
    rw [map_pow,map_pow,←pow_mul,max_eq_right]
    exact pow_le_pow_of_le_one zero_le h.small.le (by decide)
  obtain ⟨y,k⟩ := realize (A:=A) (d:=ρ^4) (position ρ B y w) rfl b h.scale
    (pow_ne_zero _ h.scale) (cover (outer_strict h hc 4) bound)
  exact no_terminal h gen hc y k


#print axioms forbidden
end Physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
