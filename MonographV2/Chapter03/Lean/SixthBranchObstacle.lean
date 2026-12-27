import SixthBranchBoundary
import SixthBranchPairs
import SixthBranchCoordinates
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Both valuation cutoffs. The first is forced by the homogeneous
equations with labels zero. On its closed side the common face controls
the six coordinates that change weight. No integral assumption on u is
part of this argument. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution
noncomputable section
set_option maxHeartbeats 490000
set_option maxRecDepth 9000

variable {E R K Γ : Type} [Field E] [CommRing R]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation E Γ} {φ : R →+* E} {f : R →+* K}


open Reduction
variable [Algebra ℚ R] [CharZero E] [CharZero K]

theorem closed_small {b : ℕ → K} {y : R} (label : f y=b 10)
    {u : Column R} (rows : First.table.rows (pack b (f ∘ u))) (hw : f (u 10)=0) :
    ∀ i, f (shifted y u i)=0 := by
  obtain ⟨a,b',e,t,p⟩ := Boundary.first_closed (pack b (f ∘ u)) rows hw
  change f (u 0)=3*b 10/8 at a
  change f (u 6)=b 10/16 at t
  intro i
  fin_cases i
  · change f (u 0-algebraMap ℚ R (3/8)*y)=0
    rw [left_const,label,a,sub_self]
  · exact b'
  · exact e
  · change f (u 6-algebraMap ℚ R (1/16)*y)=0
    rw [right_const,label,t,sub_self]
  · exact p
  · exact hw

/-- Three initial-form identities suffice to force the alternatives.
The extra coordinates of the intermediate test are genuine residues
of the differently scaled slots, including the square weight of w. -/
structure FaceTests (ν : Valuation E Γ) (φ : R →+* E) (f : R →+* K)
    (b : ℕ → K) (y : R) (x : Column E) (Z : E) : Prop where
  yLabel : f y=b 10
  outside : ∀ s : E, ν Z < ν s → ν s < 1 → ∀ u,
    Represents φ firstWeight x s u → First.table.rows (pack 0 (f ∘ u))
  first : ∀ u, Represents φ firstWeight x Z u → First.table.rows (pack b (f ∘ u))
  between : ∀ u, Represents φ firstWeight x Z u → f (u 10)=0 →
    ∀ s : E, ν (Z^3)<ν s → ν s<1 → ∀ z,
      Represents φ extraWeight (φ ∘ shifted y u) s z →
      Boundary.intermediate (pack b (augment (f ∘ u) (f ∘ z)))

theorem scale_alternatives [IsAlgClosed E] (red : Reduction ν φ f) {b : ℕ → K} {y : R} {Z : E}
    {x : Column E} (hb : AlgebraicIndependent ℚ (b ∘ pos)) (nz : Z≠0)
    (small : ∀ j, ν (x j)<1) (T : FaceTests ν φ f b y x Z) :
    (∃ u, Represents φ firstWeight x Z u ∧ f (u 10)≠0) ∨
    (∃ v, Represents φ secondWeight (translate (φ y) Z x) Z v) := by
  have outside : ∀ s : E, ν Z<ν s → ν s<1 → ∀ u, Represents φ firstWeight x s u →
      ∀ i, f (u i)=0 := by
    intro s hg hs u rep
    have e := Boundary.first_infinity _ (pack_fixed 0 (f ∘ u)) (T.outside s hg hs u rep)
    have back := congrArg (take (A:=K)) e
    rw [take_pack] at back
    intro i
    have z : take (0 : ℕ → K) i=0 := by simp [take]
    exact (congrFun back i).trans z
  obtain ⟨u,hu⟩ := red.force firstWeight (by intro j;fin_cases j <;> decide) x small Z nz outside
  by_cases hw : f (u 10)≠0
  · exact Or.inl ⟨u,hu,hw⟩
  push Not at hw
  have zero := closed_small T.yLabel (T.first u hu) hw
  have near (i : Fin 6) : ν ((φ ∘ shifted y u) i)<1 := (red.kernel _).mpr (zero i)
  right
  have exclude : ∀ s : E, ν (Z^3)<ν s → ν s<1 → ∀ z,
      Represents φ extraWeight (φ ∘ shifted y u) s z → ∀ i, f (z i)=0 := by
    intro s hg hs z rep
    have edge := T.between u hu hw s hg hs z rep
    obtain ⟨a,b',e,t,p,w⟩ := Boundary.intermediate_zero (pack b (augment (f ∘ u) (f ∘ z))) edge (ell_ne b hb)
    intro i
    fin_cases i
    · exact a
    · exact b'
    · exact e
    · exact t
    · exact p
    · exact w
  obtain ⟨z,hz⟩ := red.force extraWeight (by intro j;fin_cases j <;> decide) _ near _ (pow_ne_zero 3 nz) exclude
  exact ⟨augment u z,compose_weights y x Z u z hu hz⟩

#print axioms closed_small
#print axioms scale_alternatives
end
end MF25.ReflectionSixthPacket.Lift
