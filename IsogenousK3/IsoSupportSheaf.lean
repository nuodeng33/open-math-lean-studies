import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! Structure sheaves of reduced point closures, with their actual stalk supports. -/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
noncomputable section
namespace IsoSupport
universe u
variable {X Y : Scheme.{u}}

def supp (M : X.Modules) : Set X :=
  {x | Nontrivial (M.presheaf.stalk x)}

def supported (M : X.Modules) (i : ℕ) : Prop := ∀ x ∈ supp M, i ≤ coheight x

def pushUnit (f : Y ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)

theorem pushUnit_mem (f : Y ⟶ X) (y : Y) : f y ∈ supp (pushUnit f) := by
  let M := pushUnit f
  let a : Γ(M, ⊤) := (1 : Γ(Y, f ⁻¹ᵁ ⊤))
  have h : f y ∈ (⊤ : X.Opens) := trivial
  refine ⟨⟨M.presheaf.germ ⊤ (f y) h a, M.presheaf.germ ⊤ (f y) h 0, ?_⟩⟩
  intro he
  obtain ⟨U, hy, i, j, hij⟩ := M.presheaf.germ_eq (f y) h h a 0 he
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  change Y.presheaf.map ((Opens.map f.base).map i).op 1 =
    Y.presheaf.map ((Opens.map f.base).map j).op 0 at hij
  rw [map_one, map_zero] at hij
  exact one_ne_zero hij

theorem supp_pushUnit (f : Y ⟶ X) [IsClosedImmersion f] :
    supp (pushUnit f) = Set.range f := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    by_contra h
    let U : X.Opens := ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hu : x ∈ U := h
    let M := pushUnit f
    have hzero : ∀ t : M.presheaf.stalk x, t = 0 := by
      intro t
      obtain ⟨V, hVU, hv, s, rfl⟩ := M.presheaf.exists_le_germ_eq t hu
      have hbot : f ⁻¹ᵁ V = ⊥ := by
        apply le_bot_iff.mp
        intro y hy
        exact (hVU hy ⟨y, rfl⟩).elim
      have hss : Subsingleton Γ(Y, f ⁻¹ᵁ V) := by rw [hbot]; infer_instance
      have hs : s = 0 := hss.elim _ _
      rw [hs, map_zero]
    obtain ⟨a, b, hab⟩ := (show Nontrivial (M.presheaf.stalk x) from hx)
    exact hab ((hzero a).trans (hzero b).symm)
  · rintro _ ⟨y,rfl⟩
    exact pushUnit_mem f y

def idealOf (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

def structureOf (x : X) : X.Modules := pushUnit (idealOf x).subschemeι

theorem closed_support (x : X) : supp (structureOf x) = closure {x} := by
  rw [structureOf, supp_pushUnit, Scheme.IdealSheafData.range_subschemeι]
  rfl

theorem supported_structure (x : X) (i : ℕ) :
    supported (structureOf x) i ↔ i ≤ coheight x := by
  unfold supported
  rw [closed_support]
  refine ⟨fun h => h x (subset_closure rfl), ?_⟩
  intro hx y hy
  exact hx.trans (coheight_anti (Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hy)))

theorem integral_closure (x : X) : IsIntegral (idealOf x).subscheme := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · exact Subtype.irreducibleSpace (isIrreducible_singleton (x := x)).closure
  · apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
      (idealOf x).subschemeCover.openCover).mpr
    intro U
    apply (affine_isReduced_iff _).mpr
    apply (Ideal.isRadical_iff_quotient_reduced ((idealOf x).ideal U)).mp
    exact PrimeSpectrum.isRadical_vanishingIdeal _

end IsoSupport
