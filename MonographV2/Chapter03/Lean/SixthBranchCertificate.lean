import SixthBranchTables
import SixthBranchQuadratic
import SixthBranchExpanded

/-! The entire outstanding algebraic comparison is now a finite list of
support and coefficient checks on the polynomials computed from the two
monic divisions. No geometric lifting or exhaustion assumption remains
among these checks. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open Chart MultiplicationBudget RatJet RatJet.Sixth RatJet.Sixth.Solution
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 26000

variable {K E R κ Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [CommRing R] [Field κ] [CharZero κ] [LinearOrderedCommGroupWithZero Γ]

def shiftedSource (m : AffineB.Labels K) := translated (Source.polynomial m) (3*m 30/8) (m 30/16)

theorem second_is_shifted : secondWeight=shiftedWeight firstWeight extra := by
  funext i
  fin_cases i <;> rfl

theorem order_is_shifted : deepOrder=shiftedWeight order Boundary.gain := by
  funext i
  fin_cases i <;> rfl

structure Checks (m : AffineB.Labels K) (b : ℕ → K) : Prop where
  first : lower (Source.polynomial m) firstWeight order
  after : lower (shiftedSource m) firstWeight order
  deep : lower (shiftedSource m) secondWeight deepOrder
  firstInitial : Starts (transform (Source.polynomial m) firstWeight order) First.table b
  deepInitial : Starts (transform (shiftedSource m) secondWeight deepOrder) Deep.table b
  infinity : ∀ i, Hull.atOrigin (far (Source.polynomial m) firstWeight order) i=initial 0 (First.table.row i)
  middle : ∀ i, Hull.atOrigin (seam (shiftedSource m) firstWeight order extra Boundary.gain) i=
    initial b (Boundary.common i)

namespace Checks
variable {m : AffineB.Labels K} {b : ℕ → K}
    (h : Checks m b) (hb : AlgebraicIndependent ℚ (b ∘ pos)) {v : K} (hv : v≠0)

def pair (h : Checks m b) (hb : AlgebraicIndependent ℚ (b ∘ pos)) {v : K} (hv : v≠0) :
    Pair K where
  b := b
  independent := hb
  outer := transform (Source.polynomial m) firstWeight order
  inner := transform (shiftedSource m) secondWeight deepOrder
  outerInitial := h.firstInitial
  innerInitial := h.deepInitial
  v := v
  hv := hv

def faces (h : Checks m b) (hb : AlgebraicIndependent ℚ (b ∘ pos)) {v : K} (hv : v≠0)
    (label : m 30=b 10) (γ : K →+* E) : Faces (pair h hb hv) γ where
  far := far (Source.polynomial m) firstWeight order
  seam := seam (shiftedSource m) firstWeight order extra Boundary.gain
  far_zero := h.infinity
  seam_zero := h.middle
  far_expansion := far_identity h.first γ
  seam_expansion := by
    intro x Z t nz nt i
    change _ = atPoint (transform (Source.polynomial m) firstWeight order) γ
      (motion (γ (b 10)) t x) Z i
    rw [←label]
    exact middle_identity (p:=Source.polynomial m) (m 30) h.first h.after
      (by rw [←second_is_shifted,←order_is_shifted]; exact h.deep) γ x Z t nz nt i

omit [CharZero K] [CharZero E] in
theorem shift_coordinates (γ : K →+* E) (c : K) (Z : E) (u : Column E) :
    innerInput (γ c) Z u =
      shift (γ (3*c/8)) (γ (c/16)) (raised secondWeight Z u) Z := by
  funext i
  fin_cases i <;> simp [innerInput,shift,raised,secondWeight,map_ofNat] <;> ring

theorem compare (label : m 30=b 10) (γ : K →+* E) : Tables (pair h hb hv) γ (γ ∘ m) := by
  refine ⟨congrArg γ label,?_,?_⟩
  · intro Z u o sq i
    have ho : o^2=outerInput Z u 4 := sq
    rw [Source.polynomial_value γ m _ _ _ ho]
    change odd o i*atPoint (Source.polynomial m) γ (raised firstWeight Z u) Z i=_
    rw [decompose h.first,←mul_assoc]
    rfl
  · intro Z u o sq i
    have ho : o^2=innerInput (γ (m 30)) Z u 4 := sq
    rw [Function.comp_apply,Source.polynomial_value γ m _ _ _ ho,shift_coordinates,
      ←translated_value,←shiftedSource]
    rw [decompose h.deep,←mul_assoc]
    rfl

variable [IsAlgClosed K] [IsAlgClosed E] [IsAlgClosed κ] [Algebra ℚ R]
    {ι : K⟦X⟧ →+* E} {ν : Valuation E Γ} {y : AffineB.Labels E}
    {φ : R →+* E} {f : R →+* κ} {g : K →+* R}

theorem ordered (label : m 30=b 10) (hi : Function.Injective ι)
    (place : Pair.Place ι ν φ f g)
    (images : (ι.comp PowerSeries.C) ∘ m=Source.ratios y ((pair h hb hv).packet.direction ι))
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y) (h29 : y 29=(pair h hb hv).packet.direction ι) :
    Nat.card ((pair h hb hv).packet.Points ι ν y)=36 ∧
    Nat.card (OrderedCenter ν (y 29) F hf y hy he)=12 := by
  have t := compare h hb hv label (ι.comp PowerSeries.C)
  rw [images] at t
  exact t.ordered hi place (faces h hb hv label _) F hf hy he h29

#print axioms faces
#print axioms compare
#print axioms ordered
end Checks
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted
