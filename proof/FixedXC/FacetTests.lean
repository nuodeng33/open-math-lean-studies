module

public import FixedXC.Slice
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! A relative facet is a nonempty maximal proper exposed face. For a finite
hull we will recover its half-space presentation from this geometric definition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {d t : ℕ} {P F : Set (Point d)}

/-- Nonempty, maximal proper exposed faces, independently of any initial
presentation by inequalities. -/
structure IsFacet (P F : Set (Point d)) : Prop where
  nonempty : F.Nonempty
  exposed : IsExposed ℝ P F
  proper : F ⊂ P
  maximal : ∀ G, IsExposed ℝ P G → G ⊂ P → F ⊆ G → G ⊆ F

def facetSet (P : Set (Point d)) : Set (Set (Point d)) := {F | IsFacet P F}

def facetCount (P : Set (Point d)) : ℕ := (facetSet P).ncard

namespace Facet

abbrev Test (d : ℕ) := Point d →ᵃ[ℝ] ℝ

/-- The contact set of an affine test on a polytope. -/
def contact (P : Set (Point d)) (f : Test d) := {x ∈ P | f x = 0}

def Valid (P : Set (Point d)) (f : Test d) := ∀ x ∈ P, 0 ≤ f x

variable {f g : Test d}

theorem decomp (f : Test d) (x : Point d) : f x = f.linear x + f 0 :=
  congrFun f.decomp x

theorem contact_exposed (hf : Valid P f) : IsExposed ℝ P (contact P f) := by
  rintro ⟨a, ha, he⟩
  refine ⟨-LinearMap.toContinuousLinearMap f.linear, ?_⟩
  ext x
  change (x ∈ P ∧ f x = 0) ↔ (x ∈ P ∧ ∀ y ∈ P, -f.linear y ≤ -f.linear x)
  refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
  · intro hz y hy
    linarith only [decomp f x, decomp f y, hf y hy, hz]
  · intro h
    linarith only [decomp f x, decomp f a, hf x hx, h a ha, he]

/-- Orient an exposing functional so that it is nonnegative on the polytope. -/
theorem support (hne : F.Nonempty) (he : IsExposed ℝ P F) :
    ∃ f : Test d, Valid P f ∧ contact P f = F := by
  obtain ⟨l, rfl⟩ := he hne
  obtain ⟨a, ha, hm⟩ := hne
  let f := AffineMap.const ℝ (Point d) (l a) - l.toLinearMap.toAffineMap
  refine ⟨f, fun y hy ↦ sub_nonneg.mpr (hm y hy), ?_⟩
  ext x
  change (x ∈ P ∧ l a - l x = 0) ↔ (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x)
  refine and_congr_right fun hx ↦ ⟨fun hz y hy ↦ ?_, fun h ↦ ?_⟩
  · exact (hm y hy).trans_eq (sub_eq_zero.mp hz)
  · exact sub_eq_zero.mpr (le_antisymm (h a ha) (hm x hx))

theorem support_positive (he : IsExposed ℝ P F) (hp : F ⊂ P) (hne : F.Nonempty) :
    ∃ f : Test d, Valid P f ∧ contact P f = F ∧ ∃ x ∈ P, 0 < f x := by
  obtain ⟨f, hf, rfl⟩ := support hne he
  obtain ⟨x, hx, hn⟩ := (Set.ssubset_iff_exists.mp hp).2
  exact ⟨f, hf, rfl, x, hx, (hf x hx).lt_of_ne (fun h ↦ hn ⟨hx, h.symm⟩)⟩

abbrev hull (p : Fin t → Point d) := convexHull ℝ (Set.range p)
variable {p : Fin t → Point d}

theorem generator (p : Fin t → Point d) (i : Fin t) : p i ∈ hull p :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

theorem valid_hull (hp : ∀ i, 0 ≤ f (p i)) : Valid (hull p) f := by
  have h : Set.range p ⊆ f ⁻¹' Set.Ici 0 := by
    rintro _ ⟨i, rfl⟩
    exact hp i
  exact fun _ hx ↦ convexHull_min h (Convex.affine_preimage f (convex_Ici (𝕜 := ℝ) 0)) hx

/-- Domination on all generators propagates to the whole hull. -/
theorem dominates (a : ℝ) (h : ∀ i, a * g (p i) ≤ f (p i)) :
    ∀ x ∈ hull p, a * g x ≤ f x := by
  have he : Valid (hull p) (f - a • g) := valid_hull (fun i ↦ sub_nonneg.mpr (h i))
  exact fun x hx ↦ sub_nonneg.mp (he x hx)

/-- If each vanishing generator of `f` also annihilates `g`, a positive multiple
of `g` lies below `f` on the whole hull. Equality holds at an additional generator
where `g` is positive. -/
theorem min_ratio (hf : Valid (hull p) f) (hg : Valid (hull p) g)
    (hpos : ∃ x ∈ hull p, 0 < g x)
    (hz : ∀ i, f (p i) = 0 → g (p i) = 0) :
    ∃ a : ℝ, 0 < a ∧ (∀ x ∈ hull p, a * g x ≤ f x) ∧
      ∃ i, 0 < g (p i) ∧ f (p i) = a * g (p i) := by
  let T := Finset.univ.filter (fun i ↦ 0 < g (p i))
  have ht : T.Nonempty := by
    by_contra hempty
    have he : Valid (hull p) (-g) := by
      apply valid_hull
      intro i
      apply neg_nonneg.mpr
      exact not_lt.mp (fun hi ↦ hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    obtain ⟨x, hx, h⟩ := hpos
    exact h.not_ge (neg_nonneg.mp (he x hx))
  obtain ⟨i, hi, hi'⟩ := Finset.exists_min_image T (fun j ↦ f (p j) / g (p j)) ht
  have hp := (Finset.mem_filter.mp hi).2
  have hfp := (hf _ (generator p i)).lt_of_ne (fun h ↦ hp.ne' (hz i h.symm))
  refine ⟨_, div_pos hfp hp, dominates _ ?_, i, hp, (div_mul_cancel₀ _ hp.ne').symm⟩
  intro j
  rcases (hg _ (generator p j)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hf _ (generator p j)
  · exact (le_div_iff₀ h).mp (hi' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Inclusion between contacts of nontrivial tests can be read on the generators. -/
theorem contact_subset (hf : Valid (hull p) f) (hg : Valid (hull p) g)
    (hpos : ∃ x ∈ hull p, 0 < g x)
    (hz : ∀ i, f (p i) = 0 → g (p i) = 0) :
    contact (hull p) f ⊆ contact (hull p) g := by
  obtain ⟨a, ha, hle, _⟩ := min_ratio hf hg hpos hz
  rintro x ⟨hx, he⟩
  refine ⟨hx, le_antisymm ?_ (hg _ hx)⟩
  exact nonpos_of_mul_nonpos_right ((hle x hx).trans_eq he) ha

end Facet
end FixedXC
