import Mathlib.Algebra.Module.Submodule.Range

/-!
A graded obstruction independent of the topology of the two projections.
The source has two adjacent grades. The target may have gaps.
The preservation of equivariance by extracting shifted components is the
precise external fixed-part input used here.
-/
namespace Sweep
variable {k B W V : Type*} [Ring k] [Group B] [AddCommGroup W]
    [AddCommGroup V] [Module k W] [Module k V]

/-- Two consecutive grades. Either grade may be zero. -/
structure Two (k W : Type*) [Ring k] [AddCommGroup W] [Module k W] where
  l : W →ₗ[k] W
  h : W →ₗ[k] W
  split : ∀ x, l x + h x = x

/-- A separating family of disjoint projections, with two nonzero
projections separated by at least two grades. -/
structure Wide (k V : Type*) [Ring k] [AddCommGroup V] [Module k V] where
  p : ℤ → V →ₗ[k] V
  apart : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0
  idem : ∀ j x, p j (p j x) = p j x
  separates : ∀ x : V, (∀ i, p i x = 0) → x = 0
  lo : ℤ
  hi : ℤ
  gap : lo + 1 < hi
  first : ∃ x, p lo x ≠ 0
  last : ∃ x, p hi x ≠ 0

variable (s : Two k W) (t : Wide k V)

def partAt (u : W →ₗ[k] V) (i : ℤ) : W →ₗ[k] V :=
  ((t.p i).comp (u.comp s.l)) + ((t.p (i+1)).comp (u.comp s.h))

theorem projectAt (u : W →ₗ[k] V) (i j : ℤ) (x : W)
    (hi : j ≠ i) (hj : j ≠ i + 1) : t.p j (partAt s t u i x) = 0 := by
  change t.p j (t.p i (u (s.l x)) + t.p (i+1) (u (s.h x))) = 0
  rw [map_add, t.apart j i hi, t.apart j (i+1) hj, add_zero]

theorem notSurjective (u : W →ₗ[k] V) (i : ℤ) :
    ¬Function.Surjective (partAt s t u i) := by
  intro onto
  obtain ⟨a,ha⟩ := t.first
  obtain ⟨b,hb⟩ := t.last
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  have h := t.gap
  by_cases hi : t.lo < i
  · exact ha (projectAt s t u i t.lo x (by omega) (by omega))
  · exact hb (projectAt s t u i t.hi y (by omega) (by omega))

theorem zeroOfParts (u : W →ₗ[k] V) (hz : ∀ i, partAt s t u i = 0) :
    u = 0 := by
  apply LinearMap.ext
  intro x
  change u x = 0
  apply t.separates
  intro i
  have hq (j : ℤ) : t.p j (u (s.l x)) + t.p (j+1) (u (s.h x)) = 0 := by
    change partAt s t u j x = 0
    rw [hz]
    rfl
  have left := congrArg (t.p i) (hq i)
  have right := congrArg (t.p i) (hq (i-1))
  rw [map_add, t.idem, t.apart i (i+1) (by omega), add_zero, map_zero] at left
  rw [sub_add_cancel, map_add, t.apart i (i-1) (by omega), t.idem, zero_add,
    map_zero] at right
  rw [← s.split x, map_add, map_add, left, right, zero_add]

variable [DistribMulAction B W] [DistribMulAction B V]

def Equivariant (B : Type*) [Group B] [DistribMulAction B W]
    [DistribMulAction B V] (u : W →ₗ[k] V) : Prop :=
  ∀ (b : B) (x : W), u (b • x) = b • u x

def Irred (k B V : Type*) [Ring k] [Group B] [AddCommGroup V] [Module k V]
    [DistribMulAction B V] : Prop :=
  ∀ A : Submodule k V, (∀ (b : B) (x : V), x ∈ A → b • x ∈ A) → A = ⊥ ∨ A = ⊤

theorem surjectiveOrZero (h : Irred k B V) (u : W →ₗ[k] V)
    (hu : Equivariant B u) : Function.Surjective u ∨ u = 0 := by
  have stable : ∀ (b : B) (x : V), x ∈ LinearMap.range u → b • x ∈ LinearMap.range u := by
    intro b x hx
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨b • w,hu b w⟩
  rcases h (LinearMap.range u) stable with hz|ht
  · right
    apply LinearMap.ext
    intro x
    have hx := LinearMap.mem_range_self u x
    rw [hz] at hx
    exact hx
  · left
    intro y
    apply LinearMap.mem_range.mp
    rw [ht]
    exact Submodule.mem_top

/-- The shifted homogeneous components of a flat map remain flat. -/
def StableParts (B : Type*) [Group B] [DistribMulAction B W]
    [DistribMulAction B V] : Prop :=
  ∀ u : W →ₗ[k] V, Equivariant B u → ∀ i, Equivariant B (partAt s t u i)

theorem noMap (h : Irred k B V) (hp : StableParts s t B)
    (u : W →ₗ[k] V) (hu : Equivariant B u) : u = 0 :=
  zeroOfParts s t u fun i =>
    (surjectiveOrZero h _ (hp u hu i)).resolve_left (notSurjective s t u i)

end Sweep
