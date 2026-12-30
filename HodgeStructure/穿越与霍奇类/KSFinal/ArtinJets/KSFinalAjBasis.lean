import KSFinalAjForms
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

variable {ι : Type} (b : Basis ι K V)

def entries : forms K V →ₗ[K] Sym2 ι→K where
  toFun c := Sym2.lift ⟨fun i j => c.val (b i) (b j),fun _ _ => c.property _ _⟩
  map_add' _ _ := by
    funext z
    induction z using Sym2.inductionOn
    rfl
  map_smul' _ _ := by
    funext z
    induction z using Sym2.inductionOn
    rfl

theorem entries_inj : Function.Injective (entries b) := by
  intro c e h
  apply Subtype.ext
  apply b.ext
  intro i
  apply b.ext
  intro j
  exact congrFun h s(i,j)

def array (p : Sym2 ι→K) : V →ₗ[K] V →ₗ[K] K :=
  b.constr K fun i => b.constr K fun j => p s(i,j)

theorem array_entry (p : Sym2 ι→K) (i j : ι) :
    array b p (b i) (b j)=p s(i,j) := by rw [array,b.constr_basis,b.constr_basis]

theorem entries_onto : Function.Surjective (entries b) := by
  intro f
  have hh : array b f=(array b f).flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change array b f (b i) (b j)=array b f (b j) (b i)
    rw [array_entry,array_entry,Sym2.eq_swap]
  refine ⟨⟨array b f,fun x y => LinearMap.congr_fun (LinearMap.congr_fun hh x) y⟩,?_⟩
  funext z
  induction z using Sym2.inductionOn with
  | mk i j => exact array_entry b f i j

def tri (n : ℕ) := (n+1).choose 2

theorem dim_forms [FiniteDimensional K V] : finrank K (forms K V)=tri (finrank K V) := by
  let c := finBasis K V
  let e := LinearEquiv.ofBijective (entries c) ⟨entries_inj c,entries_onto c⟩
  rw [e.finrank_eq,finrank_fintype_fun_eq_card,Sym2.card,Fintype.card_fin]
  rfl

theorem dim_quad [FiniteDimensional K V] : finrank K (Quad K V)=tri (finrank K V) := by
  have he := Subspace.dual_finrank_eq (K:=K) (V:=↥(forms K V))
  exact he.trans dim_forms

end ArtinJets
end
end KSFinal
