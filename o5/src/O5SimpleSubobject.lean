module

public import O5Regular
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Every nonzero finite-dimensional representation has a simple subobject:
take the least dimension of a nonzero subobject. -/
open CategoryTheory CategoryTheory.Limits
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] {V W : FDRep ℂ G}

instance catalogHasZeroPalomar : HasZeroObject (FDRep ℂ G) := by
  let Z := FDRep.of (Representation.trivial ℂ G (Fin 0 → ℂ))
  refine ⟨⟨Z,(IsZero.iff_id_eq_zero Z).mpr ?_⟩⟩
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

theorem underlying_injective (f : V ⟶ W) [Mono f] : Function.Injective f.hom.hom.hom :=
  (Rep.mono_iff_injective ((forget₂ (FDRep ℂ G) (Rep ℂ G)).map f)).mp inferInstance

private theorem underlying_comm (f : V ⟶ W) (g : G) (x : V) :
    f.hom.hom.hom (V.ρ g x) = W.ρ g (f.hom.hom.hom x) :=
  DFunLike.congr_fun (congrArg (fun e => e.hom.hom) (f.comm g)) x

theorem mono_of_eq_dim_isIso (f : V ⟶ W) [Mono f]
    (h : Module.finrank ℂ V = Module.finrank ℂ W) : IsIso f := by
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨underlying_injective f,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (underlying_injective f)⟩
  have he (x : V) : e x = f.hom.hom.hom x := rfl
  have hl (g : G) (y : W) : e.symm (W.ρ g y) = V.ρ g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,he,underlying_comm,← he,e.apply_symm_apply]
  let inv : W ⟶ V := ⟨FGModuleCat.ofHom e.symm.toLinearMap,
    fun g => FGModuleCat.hom_ext (LinearMap.ext (hl g))⟩
  refine ⟨⟨inv,?_,?_⟩⟩
  · apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  · apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact e.apply_symm_apply y

theorem rank_strict {V : FDRep ℂ G} {A B : Subobject V} (h : A < B) :
    Module.finrank ℂ (A : FDRep ℂ G) < Module.finrank ℂ (B : FDRep ℂ G) := by
  have hLe := h.le
  let f := Subobject.ofLE A B hLe
  let : Mono f := mono_of_mono_fac (Subobject.ofLE_arrow hLe)
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective (underlying_injective f)) ?_
  intro he
  have : IsIso f := mono_of_eq_dim_isIso f he
  apply h.not_ge
  apply Subobject.le_of_comm (CategoryTheory.inv f)
  have hE : f ≫ B.arrow = A.arrow := Subobject.ofLE_arrow hLe
  rw [← hE, IsIso.inv_hom_id_assoc]

theorem exists_simple_subobject (h : ¬ IsZero V) :
    ∃ Z : Subobject V, Z ≠ ⊥ ∧ Simple (Z : FDRep ℂ G) := by
  classical
  let := Subobject.nontrivial_of_not_isZero h
  let P (n : ℕ) := ∃ Z : Subobject V, Z ≠ ⊥ ∧ Module.finrank ℂ (Z : FDRep ℂ G) = n
  have hP : ∃ n, P n := ⟨_,⊤,top_ne_bot,rfl⟩
  obtain ⟨Z,hz,hd⟩ := Nat.find_spec hP
  refine ⟨Z,hz, (subobject_simple_iff_isAtom Z).mpr ⟨hz,?_⟩⟩
  intro Y hY
  by_contra hn
  have hdim := rank_strict hY
  rw [hd] at hdim
  exact (Nat.not_lt_of_ge (Nat.find_min' hP (show P _ from ⟨Y,hn,rfl⟩))) hdim

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.exists_simple_subobject
