import FirstPeakOcticForceScalar
import FirstPeakThinUnitPsi
import FirstPeakSixScale

/-! An unconditional forcing inequality for the octic chart of a retained prime. The first statement uses only the four high coefficients, so adjoining either independent displacement preserves the estimate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ) (hd : (inputAt (original K σ) ρ).d=1)

include hc h in
theorem original_powers : Powers A (targetAt (original K σ) ρ) ρ := by
  let v := A.valuation
  let B := targetAt (original K σ) ρ
  obtain ⟨n,g,t⟩ := Thin.UnitPhase.physical_size hc h.coefficient
  have p : v (B.coeff 29)=v ρ^3*v (parameter K) := Direction.odd_value h hc 29 (by decide)
  have nz : B.coeff 29≠0 := v.pos_iff.mp (p.symm ▸
    mul_pos (pow_pos (v.pos_iff.mpr h.nz) 3) (v.pos_iff.mpr (parameter_ne K)))
  refine ⟨t,?_,nz,g,h.small⟩
  have a : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
  have e : Thin.UnitPhase.obstruction B=8*signal B := by
    unfold Thin.UnitPhase.obstruction signal
    ring
  change v (Thin.UnitPhase.obstruction B)=_ at n
  rw [e,map_mul,a,one_mul] at n
  exact n

include hc hs hf h hd

theorem core :
    let v := A.valuation
    let Y := targetAt (original K σ) ρ
    let w := inputAt (original K σ) ρ
    let U := max (v (evenHead Y w)) (v w.f)
    let V := max (v (oddHead Y w)) (v w.g)
    let S := bound (v ρ) U V
    v (Y.coeff 29)*v ρ^2≤S*max V (v (Y.coeff 29)*S^2) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  intro v Y w U V S
  have z := original_powers hc h
  have m := h.model hc
  have at3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have at8 : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
  have ly (i : Fin 31) : v (3*Y.coeff i.val/8)≤1 := by
    rw [map_div₀,map_mul,at3,at8,one_mul,div_one]
    exact (m.small i).le
  have eu : U≤1 := max_le (v.map_sub_le m.a (ly 30)) m.f
  have ev : V≤1 := max_le (v.map_sub_le m.b (ly 29)) m.g
  have choose (x y : K) : ∃ z : K, v z=max (v x) (v y) := by
    rcases le_total (v x) (v y) with l|l
    · exact ⟨y,(max_eq_right l).symm⟩
    exact ⟨x,(max_eq_left l).symm⟩
  obtain ⟨i,ei⟩ := choose (evenHead Y w) w.f
  obtain ⟨j,ej⟩ := choose (oddHead Y w) w.g
  obtain ⟨o,eo⟩ := choose (Y.coeff 29) j
  rw [ej] at eo
  obtain ⟨k,ek⟩ := choose i o
  obtain ⟨t,et⟩ := choose (ρ^2) k
  rw [map_pow,ek,ei] at et
  have eo' : v o=max (v (Y.coeff 29)) V := eo
  have et' : v t=max (v ρ^2) (max U (v o)) := et
  have tt : v ρ^2≤v t := (le_max_left _ _).trans et'.ge
  have tu : U≤v t := (le_max_left _ _).trans ((le_max_right _ _).trans et'.ge)
  have to' : v o≤v t := (le_max_right _ _).trans ((le_max_right _ _).trans et'.ge)
  have ow : v (Y.coeff 29)≤v o := (le_max_left _ _).trans eo'.ge
  have ov : V≤v o := (le_max_right _ _).trans eo'.ge
  have ts : v t≤1 := by
    rw [et',eo']
    exact max_le (pow_le_one₀ zero_le h.small.le) (max_le eu
      (max_le (m.small 29).le ev))
  have c := compare hc m hd z tt ow (max_le_iff.mp tu).1 (max_le_iff.mp ov).1
    (max_le_iff.mp tu).2 (max_le_iff.mp ov).2 to' ts (physical_size hs hf hd)
  have c' := z.lower.symm.trans_le c
  apply combine (v.pos_iff.mpr h.nz) h.small eu ev z.small (v.pos_iff.mpr z.positive) eo' et'
  exact c'.trans (max_le_max (max_le
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) zero_le zero_le)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) zero_le zero_le)) le_rfl)

theorem physical_forcing :
    let v := A.valuation
    let Y := targetAt (original K σ) ρ
    let w := inputAt (original K σ) ρ
    let V := right v Y w
    let S := bound (v ρ) (left v Y w) V
    v (Y.coeff 29)*v ρ^2≤S*max V (v (Y.coeff 29)*S^2) := by
  intro v Y w V S
  exact (core hc hs hf h hd).trans (monotone (max_le_max le_rfl (le_max_left _ _))
    (max_le_max le_rfl (le_max_left _ _)))

#print axioms original_powers
#print axioms core
#print axioms physical_forcing
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force

/-! Keep the octic input independent of the other charts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
structure Eighth (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ρ : K) : Prop where
  passage : Passage A.valuation x ρ
  a : A.valuation (inputAt x ρ).a<1
  b : A.valuation (inputAt x ρ).b<1
  d : (inputAt x ρ).d=1
  f : A.valuation (inputAt x ρ).f<1
  g : A.valuation (inputAt x ρ).g<1

variable {A : ValuationSubring K} {σ : FirstEmb K} {ρ : K}

theorem Eighth.powers (e : Eighth A (original K σ) ρ) (hc : CenteredAtZero A.valuation) :
    Octic.Force.Powers A (targetAt (original K σ) ρ) ρ :=
  Octic.Force.original_powers hc e.passage

#print axioms Eighth.powers
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
