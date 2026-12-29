module

public import LogRank.FibreFit

/-! A new coordinate violating a fitted equality extends the interpolation list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

theorem Model.Fits.extend (ht : M.Fits S t) {z : B} {F} (hf : F ∈ M.bank S)
    (h : ∀ i, F (t i) = M.d z (t i)) {b : Fin q × X} (hb : F b ≠ M.d z b) :
    M.Fits (insert z S) (Fin.cons b t) := by
  intro v
  obtain ⟨G,hg,he⟩ := ht (Fin.tail v)
  let L := M.bank (insert z S)
  let D := M.d z - F
  have hh := M.enlarge S z
  have hm : D ∈ L := L.sub_mem hh.2 (hh.1 hf)
  have hd : D b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  let r := (v 0 - G b) / D b
  refine ⟨G + r • D,L.add_mem (hh.1 hg) (L.smul_mem r hm),?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r]
    rw [div_mul_cancel₀ _ hd]
    ring
  | succ i =>
    have hn : D (t i) = 0 := sub_eq_zero.mpr (h _).symm
    simp only [Fin.cons_succ,Pi.add_apply,Pi.smul_apply,hn,smul_zero,add_zero]
    exact he i

def key (t : Fin k → Fin q × X) (i : Fin k) := (t i).1

def axes (t : Fin k → Fin q × X) := univ.image (key t)

theorem in_axes (t : Fin k → Fin q × X) (i : Fin k) : key t i ∈ axes t :=
  mem_image_of_mem _ (mem_univ _)

theorem extend_inj (ht : Function.Injective (key t)) {b : Fin q × X} (hb : b.1 ∉ axes t) :
    Function.Injective (key (Fin.cons b t)) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [key,Fin.cons_zero,
    Fin.cons_succ] at hij
  · rfl
  · exact (hb (hij.symm ▸ in_axes t _)).elim
  · exact (hb (hij ▸ in_axes t _)).elim
  · exact congrArg Fin.succ (ht hij)

end LogRank.Fibre
