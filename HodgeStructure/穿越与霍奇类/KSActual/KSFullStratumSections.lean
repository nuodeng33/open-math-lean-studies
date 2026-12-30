import KSFullResolveQuasi

namespace KSStratum
open Filter Topology KSRegular KSPin KSLocale KSResolve
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}

/-- A single finite-dimensional fibre is selected when the geometric locus is present.
The supports of its translates are disjoint. -/
structure Slice (J M W : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W] where
  here : V → Set J
  unique : ∀ z, (here z).Subsingleton
  evaluate : M →ₗ[ℂ] W

variable (s : Slice J M W)

def readOut (z : V) : (J → M) →ₗ[ℂ] W :=
  if h : (s.here z).Nonempty then s.evaluate.comp (LinearMap.proj h.choose) else 0

def readIn (z : V) : (J →₀ M) →ₗ[ℂ] W :=
  if h : (s.here z).Nonempty then s.evaluate.comp (FunLike.evalLinearMap ℂ (J →₀ M) h.choose) else 0

theorem outAt (z : V) {j : J} (h : j ∈ s.here z) (x : J → M) :
    readOut s z x=s.evaluate (x j) := by
  have b : (s.here z).Nonempty := ⟨j,h⟩
  rw [readOut,dite_eq_left b,s.unique z b.choose_spec h]
  rfl

theorem inAt (z : V) {j : J} (h : j ∈ s.here z) (x : J →₀ M) :
    readIn s z x=s.evaluate (x j) := by
  have b : (s.here z).Nonempty := ⟨j,h⟩
  rw [readIn,dite_eq_left b,s.unique z b.choose_spec h]
  rfl

theorem outside (z : V) (h : ¬(s.here z).Nonempty) :
    readOut s z=0 ∧ readIn s z=0 := by
  rw [readOut,readIn,dite_eq_right h,dite_eq_right h]
  exact ⟨rfl,rfl⟩

end
end KSStratum