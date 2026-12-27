module

public import FixedXC.FacetTests
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! A point of the affine span outside the hull violates a facet inequality.
Choose a strict separator with inclusion-maximal zero set on the generators. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Facet

variable {d t : ℕ} {p : Fin t → Point d} {y : Point d} {f g : Test d}

/-- Saturation compares just the finite sets of incident generator indices. -/
structure Saturated (p : Fin t → Point d) (y : Point d) (f : Test d) : Prop where
  valid : Valid (hull p) f
  neg : f y < 0
  tight : ∀ g : Test d, Valid (hull p) g → g y < 0 →
    (∀ i, f (p i) = 0 → g (p i) = 0) → ∀ i, g (p i) = 0 → f (p i) = 0

theorem saturated_of_outside (hy : y ∉ hull p) : ∃ f : Test d, Saturated p y f := by
  obtain ⟨l, u, hlo, hhi⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range p).isCompact_convexHull ℝ).isClosed hy
  let family : Set (Set (Fin t)) :=
    {T | ∃ f : Test d, Valid (hull p) f ∧ f y < 0 ∧ {i | f (p i) = 0} = T}
  have hne : family.Nonempty :=
    ⟨_, l.toLinearMap.toAffineMap - AffineMap.const ℝ _ u,
      fun x hx ↦ sub_nonneg.mpr (hhi x hx).le, sub_neg.mpr hlo, rfl⟩
  obtain ⟨_, ⟨f, hf, hneg, rfl⟩, hmax⟩ := family.toFinite.exists_maximal hne
  exact ⟨f, hf, hneg, fun g hg hny hz ↦
    fun i hi ↦ hmax ⟨g, hg, hny, rfl⟩ (fun {j} hj ↦ hz j hj) hi⟩

/-- A saturated separator cannot vanish on the whole affine span. -/
theorem Saturated.positive (h : Saturated p y f) (hy : y ∈ affineSpan ℝ (hull p)) :
    ∃ x ∈ hull p, 0 < f x := by
  by_contra! hneg
  have he : Set.EqOn f (AffineMap.const ℝ _ (0 : ℝ)) (hull p) :=
    fun x hx ↦ le_antisymm (hneg x hx) (h.valid x hx)
  exact h.neg.ne (AffineMap.eqOn_affineSpan he hy)

/-- Subtract the largest multiple of a second valid inequality that keeps
every generator nonnegative. A nonnegative value of the second test at the
outside point would give a strict separator with an additional tight row. -/
theorem Saturated.force_negative (h : Saturated p y f)
    (hg : Valid (hull p) g) (hp : ∃ x ∈ hull p, 0 < g x)
    (hz : ∀ i, f (p i) = 0 → g (p i) = 0) : g y < 0 := by
  obtain ⟨a, ha, hle, i, hi, he⟩ := min_ratio h.valid hg hp hz
  by_contra! hn
  have ht : Valid (hull p) (f - a • g) := fun x hx ↦ sub_nonneg.mpr (hle x hx)
  have hneg : (f - a • g) y < 0 :=
    sub_neg.mpr (h.neg.trans_le (mul_nonneg ha.le hn))
  have hsub (j) (hj : f (p j) = 0) : (f - a • g) (p j) = 0 := by
    change f (p j) - a * g (p j) = 0
    rw [hj, hz j hj, mul_zero, sub_zero]
  exact hi.ne' (hz i (h.tight _ ht hneg hsub i (sub_eq_zero.mpr he)))

theorem Saturated.nonempty (h : Saturated p y f) (hy : y ∈ affineSpan ℝ (hull p)) :
    (contact (hull p) f).Nonempty := by
  obtain ⟨x, hx, _⟩ := h.positive hy
  by_contra ht
  have he : (1 : ℝ) < 0 :=
    h.force_negative (g := AffineMap.const ℝ _ 1) (fun _ _ ↦ zero_le_one)
      ⟨x, hx, zero_lt_one⟩ (fun i hi ↦ (ht ⟨p i, generator p i, hi⟩).elim)
  exact zero_le_one.not_gt he

/-- The saturated contact set is a maximal proper exposed face. -/
theorem Saturated.isFacet (h : Saturated p y f) (hy : y ∈ affineSpan ℝ (hull p)) :
    IsFacet (hull p) (contact (hull p) f) := by
  have hne := h.nonempty hy
  have hfpos := h.positive hy
  refine ⟨hne, contact_exposed h.valid, ?_, ?_⟩
  · obtain ⟨x, hx, hp⟩ := hfpos
    exact ⟨fun _ h ↦ h.1, fun he ↦ hp.ne' (he hx).2⟩
  · intro G hg hproper hs
    obtain ⟨g, hgv, rfl, hpos⟩ := support_positive hg hproper (hne.mono hs)
    have hz (i) (hi : f (p i) = 0) : g (p i) = 0 := (hs ⟨generator p i, hi⟩).2
    exact contact_subset hgv h.valid hfpos (h.tight _ hgv (h.force_negative hgv hpos hz) hz)

/-- All choices of a supporting inequality defining this facet separate the
specified point. This allows any fixed choice per facet in the presentation. -/
theorem separating_facet (hy : y ∈ affineSpan ℝ (hull p)) (hout : y ∉ hull p) :
    ∃ F, IsFacet (hull p) F ∧
      ∀ g : Test d, Valid (hull p) g → contact (hull p) g = F → g y < 0 := by
  obtain ⟨f, hf⟩ := saturated_of_outside hout
  have hF := hf.isFacet hy
  refine ⟨_, hF, fun g hg hge ↦ ?_⟩
  have hp : ∃ x ∈ hull p, 0 < g x := by
    obtain ⟨x, hx, hnx⟩ := (Set.ssubset_iff_exists.mp hF.proper).2
    rw [← hge] at hnx
    exact ⟨x, hx, (hg x hx).lt_of_ne (fun hz ↦ hnx ⟨hx, hz.symm⟩)⟩
  apply hf.force_negative hg hp
  intro i hi
  have he : p i ∈ contact (hull p) g := hge.symm ▸
    (show p i ∈ contact (hull p) f from ⟨generator p i, hi⟩)
  exact he.2

end FixedXC.Facet
