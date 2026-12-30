import IsoSupportGZero

/-! Support control on affine opens, using stalks and actual section maps. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
namespace IsoSupport
universe u

variable {X : Scheme.{u}} {M N : X.Modules}

theorem zero_of_empty (hs : supp M = ∅) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext
  intro U
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app]
  ext s
  apply TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) U
  intro x _
  have h : ¬ Nontrivial (M.presheaf.stalk x) :=
    fun hx => (show x ∈ supp M from hx) |> hs.subset
  exact (not_nontrivial_iff_subsingleton.mp h).elim _ _

theorem no_support_of_sections_zero (hM : Coherent M) (U : X.affineOpens)
    (hU : Subsingleton Γ(M,U)) {x : X} (hx : x ∈ U.val) : x ∉ supp M := by
  have hzero : ∀ t : M.presheaf.stalk x, t = 0 := by
    intro t
    obtain ⟨V, hv, s, rfl⟩ := M.presheaf.exists_germ_eq t
    obtain ⟨r,hv',hr⟩ := U.2.exists_basicOpen_le (V := V) ⟨x,hv⟩ hx
    let y := M.presheaf.map (homOfLE hv').op s
    obtain ⟨n,a,he⟩ := ((hM U).2 r).1 y
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r) :=
      X.toRingedSpace.isUnit_res_basicOpen r
    have hy : y = 0 := (hu.pow n).smul_eq_zero.mp (by rw [he, hU.elim a 0, map_zero])
    dsimp [y] at hy
    rw [← M.presheaf.germ_res_apply (homOfLE hv') x hr s, hy, map_zero]
  rintro ⟨a,b,hab⟩
  exact hab ((hzero a).trans (hzero b).symm)

theorem supp_quotient (f : M ⟶ N)
    (hf : ∀ U : X.affineOpens, Function.Surjective (f.app U.val)) :
    supp N ⊆ supp M := by
  intro x hx
  have hs : Function.Surjective ((TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf) := by
    intro t
    obtain ⟨V, hv, s, rfl⟩ := N.presheaf.exists_germ_eq t
    obtain ⟨_,⟨U,hU,rfl⟩,hxU,hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hv V.isOpen
    let i := homOfLE (show U ≤ V from hUV)
    obtain ⟨a, ha⟩ := hf ⟨U,hU⟩ (N.presheaf.map i.op s)
    refine ⟨M.presheaf.germ U x hxU a, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact (congrArg (N.presheaf.germ U x hxU) ha).trans
      (N.presheaf.germ_res_apply i x hxU s)
  obtain ⟨a,b,hab⟩ := (show Nontrivial (N.presheaf.stalk x) from hx)
  obtain ⟨c,rfl⟩ := hs a
  obtain ⟨d,rfl⟩ := hs b
  exact ⟨⟨c,d,fun he => hab (by rw [he])⟩⟩

def onAffine (f : M ⟶ N) (U : X.affineOpens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun := f.app U.val
  map_add' := map_add (f.app U.val).hom
  map_smul' := f.app_smul

end IsoSupport
