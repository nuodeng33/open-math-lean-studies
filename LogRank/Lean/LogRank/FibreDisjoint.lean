module

public import LogRank.FibreExtension

/-! Two independent lists have disjoint sets of input coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

structure Pair (M : Model g a) (S : Finset B) (t w : Fin k → Fin q × X) : Prop where
  size : S.card ≤ k
  left : M.Fits S t
  right : M.Fits S w
  injl : Function.Injective (key t)
  injr : Function.Injective (key w)
  disj : Disjoint (axes t) (axes w)

def unused (t w : Fin k → Fin q × X) (b : Fin q × X) := b.1 ∉ axes t ∪ axes w

theorem axes_cons (b : Fin q × X) (t : Fin k → Fin q × X) :
    axes (Fin.cons b t) = insert b.1 (axes t) := by
  ext i
  simp only [axes,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨j.succ,rfl⟩

theorem Pair.add (h : Pair M S t w) {z : B} {b d : Fin q × X}
    (hb : unused t w b) (hd : unused t w d) (he : d.1 ≠ b.1)
    (hl : M.Fits (insert z S) (Fin.cons b t)) (hr : M.Fits (insert z S) (Fin.cons d w)) :
    Pair M (insert z S) (Fin.cons b t) (Fin.cons d w) := by
  have hb' : b.1 ∉ axes t ∧ b.1 ∉ axes w := by simpa [unused] using hb
  have hd' : d.1 ∉ axes t ∧ d.1 ∉ axes w := by simpa [unused] using hd
  refine ⟨(card_insert_le _ _).trans (Nat.succ_le_succ h.size),hl,hr,
    extend_inj h.injl hb'.1,extend_inj h.injr hd'.2,?_⟩
  rw [axes_cons,axes_cons,disjoint_insert_left,disjoint_insert_right]
  simp only [mem_insert,Ne.symm he,hd'.1,hb'.2,h.disj,or_self,not_false_eq_true,and_self]

theorem axes_budget (t w : Fin k → Fin q × X) : (axes t ∪ axes w).card ≤ 2*k := by
  have hm (l : Fin k → Fin q × X) : (axes l).card ≤ k := by
    simpa [axes] using (card_image_le (s := univ) (f := key l))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (hm t) (hm w))

end LogRank.Fibre
