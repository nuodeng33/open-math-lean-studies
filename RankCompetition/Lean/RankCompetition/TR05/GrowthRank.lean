module

public import RankCompetition.TR05.GroupMinors

/-!
Rank and intersection dimensions on one polynomial open set.
Membership on such an open set extends to every parameter where
the dimension of the moving space is maximal.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]

theorem General.lift {P : X → Prop} (h : General P) {f : D → X}
    (hf : PMap f) (hs : Function.Surjective f) : General (fun y => P (f y)) := by
  obtain ⟨g,hg,⟨z,hz⟩,hp⟩ := h
  obtain ⟨y,rfl⟩ := hs z
  exact ⟨_,hg.comp hf,⟨y,hz⟩,fun _ ht => hp _ ht⟩

theorem General.left {P : X × D → Prop} (h : General P) :
    ∃ x, General (fun y => P (x,y)) := by
  obtain ⟨g,hg,⟨⟨x,y⟩,hxy⟩,hp⟩ := h
  exact ⟨x,_,hg.comp ((PMap.const x).prod PMap.id),⟨y,hxy⟩,fun _ ht => hp _ ht⟩

namespace Growth

variable [FiniteDimensional ℝ V]

def Maximal (L : X → D →ₗ[ℝ] V) (x : X) : Prop :=
  ∀ y, finrank ℝ (L y).range ≤ finrank ℝ (L x).range

theorem lower (L : X → D →ₗ[ℝ] V) (hp : ∀ z, PMap (fun x => L x z)) (a : X) :
    General (fun x => finrank ℝ (L a).range ≤ finrank ℝ (L x).range) := by
  obtain ⟨s,hs⟩ := (L a).rangeRestrict.exists_rightInverse_of_surjective
    (L a).range_rangeRestrict
  have hi : Function.Injective ((L a).comp s) := by
    intro u v he
    have ht : ((L a).rangeRestrict.comp s) u = ((L a).rangeRestrict.comp s) v :=
      Subtype.ext he
    rw [hs] at ht
    exact ht
  apply (general_injective (fun x => (L x).comp s) (fun z => hp (s z)) hi).mono
  intro x hx
  rw [← LinearMap.finrank_range_of_inj hx]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range s (L x))

theorem maximal (L : X → D →ₗ[ℝ] V) (hp : ∀ z, PMap (fun x => L x z)) :
    General (Maximal L) := by
  let S := Set.range fun x => finrank ℝ (L x).range
  have hb : BddAbove S := by
    refine ⟨finrank ℝ V,?_⟩
    rintro _ ⟨x,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨a,ha⟩ := Nat.sSup_mem (Set.range_nonempty (f:=fun x => finrank ℝ (L x).range)) hb
  refine (lower L hp a).mono ?_
  intro x hx y
  refine le_trans ?_ hx
  change finrank ℝ (L a).range = sSup S at ha
  rw [ha]
  exact le_csSup hb ⟨y,rfl⟩

variable [FiniteDimensional ℝ X]

theorem inf_const (L : X → D →ₗ[ℝ] V) (hp : ∀ z, PMap (fun x => L x z))
    (C : Submodule ℝ V) :
    ∃ a : ℕ, General (fun x => finrank ℝ ↥(C ⊓ (L x).range) = a) := by
  let M (x) := C.subtype.coprod (L x)
  have hm' (x) : (M x).range = C ⊔ (L x).range := by
    unfold M
    rw [LinearMap.range_coprod,Submodule.range_subtype]
  have hm : ∀ z, PMap (fun x => M x z) :=
    fun z => (PMap.const (C.subtype z.1)).add (hp z.2)
  have H := (maximal L hp).and (maximal M hm)
  obtain ⟨a,ha,ha'⟩ := H.some
  refine ⟨finrank ℝ ↥(C ⊓ (L a).range),H.mono ?_⟩
  rintro x ⟨hx,hx'⟩
  have he := le_antisymm (hx a) (ha x)
  have he' := le_antisymm (hx' a) (ha' x)
  rw [hm',hm'] at he'
  have hx₁ := C.finrank_sup_add_finrank_inf_eq (L x).range
  have := C.finrank_sup_add_finrank_inf_eq (L a).range
  omega

theorem extend (L : X → D →ₗ[ℝ] V) (hp : ∀ z, PMap (fun x => L x z))
    {v : V} (h : General (fun x => v ∈ (L x).range))
    {a : X} (ha : Maximal L a) : v ∈ (L a).range := by
  let C := Submodule.span ℝ ({v} : Set V)
  let M (x) := C.subtype.coprod (L x)
  have hm' (x) : (M x).range = C ⊔ (L x).range := by
    unfold M
    rw [LinearMap.range_coprod,Submodule.range_subtype]
  have hm : ∀ z, PMap (fun x => M x z) :=
    fun z => (PMap.const (C.subtype z.1)).add (hp z.2)
  obtain ⟨x,hx,hv⟩ := ((lower M hm a).and h).some
  have hc : C ≤ (L x).range := (Submodule.span_singleton_le_iff_mem ..).mpr hv
  rw [hm',hm',sup_eq_right.mpr hc] at hx
  have he : (L a).range = C ⊔ (L a).range :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (hx.trans (ha x))
  apply (Submodule.span_singleton_le_iff_mem ..).mp
  exact (sup_eq_right.mp he.symm)

end Growth
end RankCompetition.TR05.Group
