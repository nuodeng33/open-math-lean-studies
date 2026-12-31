import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! The splitting and trace argument, valid for pointed objects in any
monoidal category with a specified dual for the tested object. -/
namespace DegreeKoszul
open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

structure Seed (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  Y : C
  point : 𝟙_ C ⟶ Y

namespace Seed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def retreats (A : Seed C) (P : C) : Prop :=
  ∃ v : P ⊗ A.Y ⟶ P, P ◁ A.point ≫ v = (ρ_ P).hom

def attach (A B : Seed C) : Seed C :=
  ⟨A.Y ⊗ B.Y, A.point ≫ (ρ_ A.Y).inv ≫ A.Y ◁ B.point⟩

def chain (l : List (Seed C)) : Seed C :=
  l.foldr attach ⟨𝟙_ C, 𝟙 _⟩

theorem two (A B : Seed C) (P : C) (h : A.retreats P) (k : B.retreats P) :
    (A.attach B).retreats P := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨(α_ P A.Y B.Y).inv ≫ v ▷ B.Y ≫ w, ?_⟩
  dsimp only [attach]
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, ← rightUnitor_tensor_inv_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hw]
  simp [hv]

theorem all (P : C) (l : List (Seed C)) (h : ∀ A ∈ l, A.retreats P) :
    (chain l).retreats P := by
  induction l with
  | nil => exact ⟨(ρ_ P).hom, by simp [chain]⟩
  | cons A l ih =>
    exact two A (chain l) P (h A List.mem_cons_self)
      (ih fun B hb => h B (List.mem_cons_of_mem A hb))

noncomputable def mark (P D Q : C) [ExactPairing D P]
    (u : P ⟶ P ⊗ Q) (ev : D ⊗ P ⟶ 𝟙_ C) : 𝟙_ C ⟶ Q :=
  tensorLeftHomEquiv (𝟙_ C) D P (P ⊗ Q) ((ρ_ P).hom ≫ u) ≫
    (α_ D P Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom

theorem factor (A : Seed C) (P D Q : C) [ExactPairing D P]
    (u : P ⟶ P ⊗ Q) (ev : D ⊗ P ⟶ 𝟙_ C) (h : A.retreats P) :
    ∃ w : A.Y ⟶ Q, mark P D Q u ev = A.point ≫ w := by
  obtain ⟨v,hv⟩ := h
  refine ⟨tensorLeftHomEquiv A.Y D P (P ⊗ Q) (v ≫ u) ≫
    (α_ D P Q).inv ≫ ev ▷ Q ≫ (λ_ Q).hom, ?_⟩
  unfold mark
  rw [← hv, Category.assoc, ← Category.assoc A.point]
  congr 1
  apply (tensorLeftHomEquiv (𝟙_ C) D P (P ⊗ Q)).symm.injective
  rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

theorem silent [HasZeroMorphisms C] (l : List (Seed C)) (P D Q : C)
    [ExactPairing D P] (u : P ⟶ P ⊗ Q) (ev : D ⊗ P ⟶ 𝟙_ C)
    (h : ∀ A ∈ l, A.retreats P) (hv : ∀ w : (chain l).Y ⟶ Q, w = 0) :
    mark P D Q u ev = 0 := by
  obtain ⟨w,hw⟩ := factor _ P D Q u ev (all P l h)
  rw [hw,hv w,comp_zero]

end Seed
end DegreeKoszul
