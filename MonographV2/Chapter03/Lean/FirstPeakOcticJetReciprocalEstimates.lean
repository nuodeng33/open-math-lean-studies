import FirstPeakOcticJetApplied

/-! Vary only the weight-five signal. The full fourth-order support remains strict when that signal is as large as the product of the two companion scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

variable {R : Type} [CommRing R]
def moved (y : R[X]) (j : R) := y+C j*X^27

theorem center {y : R[X]} (hy : Centered y 32) (j : R) : Centered (moved y j) 32 := by
  have e : (C j*X^27).natDegree≤27 := monomial_bound j 27
  unfold moved
  exact hy.add (by omega)

theorem unaltered (y : R[X]) (j : R) {i : ℕ} (h : i≠27) :
    (moved y j).coeff i=y.coeff i := by
  rw [moved,coeff_add,coeff_C_mul_X_pow,ite_eq_right h,add_zero]

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
   {y : K[X]} {w : RowInput K} {ρ a b d o : K}

omit [CharZero K] in
theorem signal (y : K[X]) (j : K) :
    Force.signal (moved y j)=Force.signal y+j := by
  unfold Force.signal
  rw [unaltered _ _ (by decide : (29:ℕ)≠27),unaltered _ _ (by decide : (30:ℕ)≠27),
    moved,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl]
  ring

omit [CharZero K] in
theorem unchanged (y : K[X]) (w : RowInput K) (j d o : K) (i : ℕ) (hi : i≠13) :
    packed (moved y j) w d o i=packed y w d o i := by
  by_cases lo : i<20
  · interval_cases i <;> first
      | contradiction
      | rfl
      | simp (disch := decide) only [packed,Force.evenHead,Force.oddHead,unaltered]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp lo)
  rw [add_comm,packed,packed]
  by_cases e : n<23
  · rw [ite_eq_left e,ite_eq_left e,unaltered _ _ (by omega)]
  rw [ite_eq_right e,ite_eq_right e]

omit [CharZero K] in
theorem same_raw (y : K[X]) (w : RowInput K) (j : K) (i : ℕ) (hi : i≠13) :
    bare (moved y j) w i=bare y w i := by
  by_cases lo : i<19
  · interval_cases i <;> first
      | contradiction
      | rfl
      | simp (disch := decide) only [bare,Force.evenHead,Force.oddHead,unaltered]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp lo)
  rw [add_comm]
  rfl

variable (z : Basis A y w ρ a b) (free : Free A w)
    (j : K) (bound : A.valuation (Force.signal y+j)≤A.valuation a*A.valuation b)

omit [CharZero K] in
include z free bound in
theorem integral (s : Scales A y ρ a b d o) (i : ℕ) :
    A.valuation (packed (moved y j) w d o i)≤1 := by
  by_cases hi : i=13
  · subst i
    obtain ⟨dn,on'⟩ := z.positive s
    let v := A.valuation
    have ad : v a≤v d := (le_max_left _ _).trans s.top.ge
    have bo : v b≤v o := (le_max_left _ _).trans s.oddTop.ge
    rw [packed,signal,map_div₀,div_le_one₀ (v.pos_iff.mpr (mul_ne_zero on' dn)),map_mul,mul_comm (v o)]
    exact bound.trans (mul_le_mul ad bo zero_le zero_le)
  rw [unchanged _ _ _ _ _ _ hi]
  exact z.integral free s i

omit [CharZero K] in
include z free bound in
theorem raw (i : ℕ) :
    A.valuation (bare (moved y j) w i)≤Weight.value (A.valuation a) (A.valuation b)
      (A.valuation ρ^2) (A.valuation (y.coeff 29)) (tag i) := by
  by_cases e : i=13
  · subst i
    simpa [bare,signal,show Rates.tag 13=⟨1,1,0,0⟩ from rfl,Weight.value] using bound
  rw [same_raw _ _ _ _ e]
  exact z.raw free i

#print axioms center
#print axioms signal
#print axioms integral
#print axioms raw
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The integral estimates remain uniform after moving only the degree-27 target coefficient. The new signal may be any element of the mixed direction ball. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open FiniteLayer (expr_map)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b d o : K}
    (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b) (free : Free A w)
    (j : K) (bound : A.valuation (Force.signal y+j)≤A.valuation a*A.valuation b)
include hc z free bound

theorem expansion_at (s : Scales A y ρ a b d o) :
    Expansion A.valuation (packed (moved y j) w d o) (A.valuation a) (A.valuation b) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let x (i : ℕ) := liftTo A _ (integral z free j bound s i)
  let φ := rat A.subtype
  have inj : Function.Injective φ := A.subtype_injective
  have bd (r : A) : A.valuation (φ r)≤1 := (A.valuation_le_one_iff _).mpr r.property
  have same : φ ∘ x=packed (moved y j) w d o := rfl
  obtain ⟨dn,on'⟩ := z.positive s
  have h : Normed φ A.valuation x (A.valuation a) (A.valuation b)
      (A.valuation ρ^2) (A.valuation (y.coeff 29)) := by
    refine ⟨s.top,?_,?_⟩
    · change A.valuation d*A.valuation (o/d)=_
      rw [←map_mul,mul_div_cancel₀ _ dn]
      exact s.oddTop
    intro i
    rw [inputAt,expr_map,same]
    change A.valuation (inputAt _ i)≤_
    rw [unpack _ _ _ _ dn on']
    exact raw z free j bound i
  exact expansion φ inj A.valuation z.sizes h bd

omit hc z free bound [Algebra PencilField K] in
def row (y : K[X]) (w : RowInput K) :=
  adjusted (y.coeff 30) (y.coeff 29) (rows y w)

omit hc z free bound [Algebra PencilField K] in
structure Approx (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (a b : K) : Prop where
  e0 : A.valuation (row y w 0-Paired.h0 (principal (bare y w)))<A.valuation a*A.valuation b
  e1 : A.valuation (row y w 1-Paired.h1 (principal (bare y w)))<A.valuation a
  e2 : A.valuation (row y w 2-Paired.h2 (principal (bare y w)))<A.valuation b
  e3 : A.valuation (row y w 3-Paired.h3 (principal (bare y w)))<A.valuation a*A.valuation b
  e4 : A.valuation (row y w 4-Paired.h4 (principal (bare y w)))<A.valuation a*A.valuation b
  e5 : A.valuation (row y w 5-Paired.h5 (principal (bare y w)))<A.valuation a
  e6 : A.valuation (row y w 6-Paired.h6 (principal (bare y w)))<A.valuation b
  e7 : A.valuation (row y w 7-Paired.h7 (principal (bare y w)))<A.valuation a*A.valuation b
  e8 : A.valuation (row y w 8-Paired.h8 (principal (bare y w)))<A.valuation a
  e9 : A.valuation (row y w 9-Paired.h9 (principal (bare y w)))<A.valuation b
  e10 : A.valuation (row y w 10-Paired.h10 (principal (bare y w)))<A.valuation a*A.valuation b

theorem moved_estimate (hy : Centered y 32) (hd : w.d=1) :
    Approx A (moved y j) w a b := by
  obtain ⟨d,o,s⟩ := choose_amplitudes A y ρ a b
  obtain ⟨dn,on'⟩ := z.positive s
  have e := expansion_at hc z free j bound s
  have h (i : Fin 11) : exactRow (packed (moved y j) w d o) i=row (moved y j) w i.val := by
    rw [exactRow,unpack_labels _ _ _ _ dn on' (center hy j),unpack_data _ _ _ _ dn on' hd,
      unpack _ _ _ _ dn on']
    rfl
  constructor
  · have q := e.e0
    rw [gap,h,read0,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e1
    rw [gap,h,read1,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e2
    rw [gap,h,read2,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e3
    rw [gap,h,read3,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e4
    rw [gap,h,read4,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e5
    rw [gap,h,read5,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e6
    rw [gap,h,read6,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e7
    rw [gap,h,read7,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e8
    rw [gap,h,read8,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e9
    rw [gap,h,read9,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e10
    rw [gap,h,read10,unpack _ _ _ _ dn on'] at q
    exact q

#print axioms expansion_at
#print axioms moved_estimate
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
