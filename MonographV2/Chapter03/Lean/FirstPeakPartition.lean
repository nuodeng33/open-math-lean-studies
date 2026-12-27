import FirstPoleOdd
import FirstPoleSubring

/-! The physical high-slot partition on the first pencil. In the
tenth chart the ninth slot can be a unit. In the lower two remainder
charts the eighth slot may be a unit as well. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Semilinear Polynomial MF25.BGenericSquare StagesB BRowBridge
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 25000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

inductive Chart (T : Six K) (F G : K) : Prop
  | balanced (ha : T.a=1) (hb : v T.b=1) : Chart T F G
  | tenthG (ha : T.a=1) (hb : v T.b<1) (hg : v G=1) : Chart T F G
  | tenthSmall (ha : T.a=1) (hb : v T.b<1) (hg : v G<1) : Chart T F G
  | ninth (ha : v T.a<1) (hb : T.b=1) : Chart T F G
  | fifth (ha : v T.a<1) (hb : v T.b<1) (hz : v T.z<1)
      (hg : T.g=1) (vg : v G=1) (eg : v (G-3)<1) (ef : v (F-3*T.f)<1) : Chart T F G
  | sixth (ha : v T.a<1) (hb : v T.b<1) (hz : v T.z<1)
      (hg : v T.g<1) (vg : v G<1) (hf : T.f=1) (vf : v F=1) (ef : v (F-3)<1) : Chart T F G
  | eighth (ha : v T.a<1) (hb : v T.b<1) (hz : v T.z<1)
      (hg : v T.g<1) (vg : v G<1) (hf : v T.f<1) (vf : v F<1) (hd : T.d=1) : Chart T F G

theorem refine_chart {T : Six K} {F G : K} (ht : Six.bounded v T) (hg : v G≤1)
    (h : Six.Leading v T F G) : Chart v T F G := by
  cases h with
  | tenth ha =>
    rcases ht.2.1.lt_or_eq with hb|hb
    · rcases hg.lt_or_eq with g|g
      · exact .tenthSmall ha hb g
      · exact .tenthG ha hb g
    · exact .balanced ha hb
  | ninth ha hb => exact .ninth ha hb
  | tail ha hb hz ef eg low =>
    cases low with
    | fifth g e u => exact .fifth ha hb hz g u e ef
    | sixth g sg f e u => exact .sixth ha hb hz g sg f u e
    | octic g sg f sf d => exact .eighth ha hb hz g sg f sf d

variable [CharZero K] [Algebra PencilField K]

structure Passage (x : AffineB.Fiber (target K dst₁)) (ρ : K) : Prop where
  nz : ρ≠0
  small : v ρ<1
  targetSmall : Six.tiny v ((Six.top (AffineB.F x.val) 32).atScale ρ)
  top : Six.bounded v ((highCoeffs x.val).atScale ρ)
  F : v (ρ^6*(originalRows x.val).F)≤1
  G : v (ρ^7*(originalRows x.val).G)≤1
  chart : Chart v ((highCoeffs x.val).atScale ρ)
    (ρ^6*(originalRows x.val).F) (ρ^7*(originalRows x.val).G)

variable {v} (hc : CenteredAtZero v)
include hc

theorem extract (x : AffineB.Fiber (target K dst₁)) (h : Alternatives v x.val)
    (hu : ¬Six.bounded v (highCoeffs x.val)) : ∃ ρ, Passage v x ρ := by
  obtain ⟨ρ,nz,small,t,sel⟩ := h.resolve_left hu
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have b := Six.scaled_target v (high_target hc x) small
  have bc : Six.bounded v ((Six.top (AffineB.F x.val) 32).atScale ρ) := by
    obtain ⟨a,c,d,z,f,g⟩ := b
    exact ⟨a.le,c.le,d.le,z.le,f.le,g.le⟩
  have e := Cubic.integral_remainders v ((Six.physical x.val).scale ρ) bc t two.le three.le
  exact ⟨ρ,nz,small,b,t,e.1,e.2,refine_chart v t e.2 sel⟩

variable [IsAlgClosed K]

theorem odd_chart (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    retainedAway q ∧ Odd (firstRamification q) ∧ Odd (firstInertia q) ∧
    ∃ σ : FirstEmb K, supports v q σ ∧ escapes v (original K σ) ∧
      ¬packet v (original K σ) ∧
      (Six.bounded v (highCoeffs (original K σ).val) ∨
        ∃ ρ, Passage v (original K σ) ρ) := by
  obtain ⟨r,e,f,σ,s,u,n,a⟩ := odd_place_chart hc i hq
  refine ⟨r,e,f,σ,s,u,n,?_⟩
  by_cases ht : Six.bounded v (highCoeffs (original K σ).val)
  · exact .inl ht
  · exact .inr (extract hc _ a ht)

#print axioms refine_chart
#print axioms extract
#print axioms odd_chart
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
