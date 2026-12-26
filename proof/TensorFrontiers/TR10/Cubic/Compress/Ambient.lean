module

public import TensorFrontiers.TR10.Cubic.Compress

/-! A counterexample in the slice dimension extends to every larger ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

namespace Compress

variable {d m n : ℕ}

theorem liftAll_symmetric {T : Tensor d m} (hs : Symmetric T) (L : Fin n → Fin m → ℂ) :
    Symmetric (liftAll L T) := by
  intro π a
  let p : Equiv.Perm (Word d m) := {
    toFun := fun w => w ∘ π
    invFun := fun w => w ∘ π.symm
    left_inv := by intro w; funext i; simp
    right_inv := by intro w; funext i; simp
  }
  unfold liftAll
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i, L (a (π i)) (w (π i))) * T (w ∘ π) = _
  rw [hs π w, Equiv.prod_comp π (fun i => L (a i) (w i))]

def inclusion (h : m ≤ n) (i : Fin n) (j : Fin m) : ℂ :=
  if Fin.castLE h j = i then 1 else 0

theorem select_inclusion (h : m ≤ n) (T : Tensor d m) :
    select (Fin.castLE h) (liftAll (inclusion h) T) = T := by
  funext w
  simp only [select,liftAll,Function.comp_apply,inclusion,(Fin.castLE_injective h).eq_iff]
  rw [Finset.sum_eq_single w]
  · simp
  · intro a _ ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi),zero_mul]
  · simp

/-- Extend the ambient dimension while preserving both entire rank profiles. -/
theorem ambient (h : m ≤ n) {T : Tensor d m} (hs : Symmetric T) :
    ∃ U : Tensor d n, Symmetric U ∧
      (∀ r, Border T r ↔ Border U r) ∧ (∀ r, SymBorder T r ↔ SymBorder U r) := by
  let U := liftAll (inclusion h) T
  have he : liftAll (inclusion h) (select (Fin.castLE h) U) = U := by
    unfold U
    rw [select_inclusion]
  have hh := preserves he
  rw [show select (Fin.castLE h) U = T from select_inclusion h T] at hh
  exact ⟨U,liftAll_symmetric hs _,hh⟩

theorem comon_mono (h : m ≤ n) (hc : Comon d n) : Comon d m := by
  intro T hs r
  obtain ⟨U,hu,hb,hy⟩ := ambient h hs
  exact (hb r).trans ((hc U hu r).trans (hy r).symm)

end Compress

variable {m n : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

/-- A single full-minor obstruction yields failure in every ambient dimension
at least its ordinary border rank. -/
theorem Rigid.not_comon (h : Rigid T p c) (e : Fin n ≃ ι)
    (hs : Symmetric (encode e T)) (hb : Border (encode e T) (Fintype.card κ))
    (hn : ¬ SymBorder (encode e T) (Fintype.card κ)) (hm : Fintype.card κ ≤ m) :
    ¬ Comon 3 m := by
  obtain ⟨_,U,hu,_,ho,hno,_⟩ := h.compress e hs hb hn
  exact fun hc => hno ((Compress.comon_mono hm hc U hu _).mp ((ho _).mpr le_rfl))

end TensorFrontiers.TR10.Cubic
