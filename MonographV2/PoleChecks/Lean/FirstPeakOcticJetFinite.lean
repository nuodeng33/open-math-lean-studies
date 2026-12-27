import FirstPeakOcticJetReciprocalLimit
import SecondPoleLinkPeakExtraAlphaEnd
import FirstPeakOcticJetEnd

/-! Both projective charts of the reciprocal direction map into the same seven-row system. In the direct chart the extra degree-30 triangular term is canceled by row six. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K]

theorem alpha_top {a b f g n P Q u d : K} (nz : u≠0 ∨ d≠0)
    (m : 120*a*b+n=0) (e1 : -8*a*d+f*u=0) (e2 : -8*b*d+g*u=0)
    (e3 : 80*a*b*d+u*(2*Residual.T b P Q+3*(a*g+b*f))=0) :
    Alpha.Top a b f g n P Q := by
  refine ⟨m,?_⟩
  by_cases k : d=0
  · right
    have q := nz.resolve_right (not_not.mpr k)
    rw [k,mul_zero,zero_add] at e1 e2 e3
    exact ⟨(mul_eq_zero.mp e1).resolve_right q,(mul_eq_zero.mp e2).resolve_right q,
      (mul_eq_zero.mp e3).resolve_left q⟩
  left
  refine ⟨u/d,?_,?_,?_⟩
  · apply mul_right_cancel₀ k
    rw [zero_mul,add_mul,mul_right_comm (u/d),div_mul_cancel₀ _ k]
    linear_combination e1
  · apply mul_right_cancel₀ k
    rw [zero_mul,add_mul,mul_right_comm (u/d),div_mul_cancel₀ _ k]
    linear_combination e2
  apply mul_right_cancel₀ k
  rw [zero_mul,add_mul,mul_right_comm (u/d),div_mul_cancel₀ _ k]
  linear_combination e3-d*m/3

theorem Boundary.impossible {q : Paired.Point K} {u d : K}
    (m : Boundary q u d) (o : Oriented q) (t0 : (3*q.t+3)^2≠30) : False := by
  have e1 := m.rows 1 (by decide)
  have e2 := m.rows 2 (by decide)
  have e3 := m.rows 3 (by decide)
  have e4 := m.rows 4 (by decide)
  have e5 := m.rows 5 (by decide)
  have e6 := m.rows 6 (by decide)
  have e7 := m.rows 7 (by decide)
  have e8 := m.rows 8 (by decide)
  have e9 := m.rows 9 (by decide)
  have e10 := m.rows 10 (by decide)
  change f1 q 0 u d=0 at e1
  unfold f1 at e1
  change f2 q 0 u d=0 at e2
  unfold f2 at e2
  change f3 q 0 (-6*residueColumn q) u d=0 at e3
  unfold f3 residueColumn at e3
  change f4 q 0 (-6*residueColumn q)=0 at e4
  unfold f4 residueColumn at e4
  change f5 q=0 at e5
  unfold f5 at e5
  change f6 q=0 at e6
  unfold f6 at e6
  change f7 q 0 (-6*residueColumn q)=0 at e7
  unfold f7 residueColumn at e7
  change f8 q=0 at e8
  unfold f8 at e8
  change f9 q=0 at e9
  unfold f9 at e9
  change f10 q 0 (-6*residueColumn q)=0 at e10
  unfold f10 residueColumn at e10
  rcases o with ⟨l,a⟩|⟨p,k,l,a⟩
  · rw [l] at e2 e3 e4 e6 e7 e9 e10
    apply Alpha.impossible (t:=q.t) (c:=q.c) a _ _ t0
    · apply alpha_top m.live m.mixed
      · linear_combination e1/54
      · linear_combination e2/54
      unfold Residual.T
      linear_combination e3/54
    constructor
    · unfold Alpha.Rows.d4
      linear_combination e4/54
    · unfold Alpha.Rows.d5
      linear_combination e5/54
    · unfold Alpha.Rows.d6
      linear_combination e6/54
    · unfold Alpha.Rows.d7
      linear_combination e7/54
    · unfold Alpha.Rows.d8
      linear_combination e8/54
    · unfold Alpha.Rows.d9
      linear_combination e9/54
    · unfold Alpha.Rows.d10
      linear_combination (e10-q.Z*e6)/54
  simp only [p,k,l] at e1 e3 e4 e5 e7 e8 e10
  apply Alpha.impossible (t:=q.t) (c:=q.c) a _ _ t0
  · apply alpha_top m.live
    · linear_combination m.mixed
    · linear_combination e2/54
    · linear_combination e1/54
    unfold Residual.T
    linear_combination e3/54
  constructor
  · unfold Alpha.Rows.d4
    linear_combination e4/54
  · unfold Alpha.Rows.d5
    linear_combination e6/54
  · unfold Alpha.Rows.d6
    linear_combination e5/54
  · unfold Alpha.Rows.d7
    linear_combination e7/54
  · unfold Alpha.Rows.d8
    linear_combination e9/54
  · unfold Alpha.Rows.d9
    linear_combination e8/54
  · unfold Alpha.Rows.d10
    linear_combination e10/54

#print axioms alpha_top
#print axioms Boundary.impossible
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! For the retained octic branch assume only that the original normalized quartic and constant are integral. The half-difference and quotient constant follow. The remaining two residual affine tests both have nonzero fifth and ninth direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare Residual IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem integral_base (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (e : Eighth A (original K σ) ρ) (hq : retainedAway q)
    (ht : A.valuation (Peak.inputAt (original K σ) ρ).t≤1)
    (h0 : A.valuation (Peak.inputAt (original K σ) ρ).c≤1) :
    let w := Peak.inputAt (original K σ) ρ
    A.valuation w.x≤1 ∧ A.valuation w.u≤1 ∧ Affine (red A w.x) (red A w.t) (red A w.c) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let h := e.passage
  have x : A.valuation (Peak.inputAt (original K σ) ρ).x≤1 := by
    by_contra! pole
    obtain ⟨s,r⟩ := Octic.short hc hs hf h e.a e.b e.d e.f e.g ht
    have m := Force.choose hc hs hq hf e (z:=1) (.inl rfl)
      (by rw [one_mul];exact s) (by rw [one_mul];exact r)
    obtain ⟨a,b,t⟩ := amplitudes_at hc h m
    obtain ⟨r,u,d,rt,_,o,g⟩ := InverseX.boundary hc h.coefficient
      (Force.original_powers hc h) t (h.model hc) e.d ht h0 pole
    exact g.impossible o (by rw [rt];exact Octic.descend hs hf e.d ht)
  exact ⟨x,finite hc hs hf e hq x ht h0⟩

#print axioms integral_base
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
