module

public import LogRank.SliceBuckets

/-! For each usable axis a single set of row representatives works for every permitted endpoint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable [Fintype X] {g : (Fin q → X) → B → Bool} {P : Plan g a}

def Visible (g : (Fin q → X) → B → Bool) (H : B → Finset (Fin q)) :=
  ∀ i, (∃ z, i ∉ H z) → ∃ U : Finset X, 7*Fintype.card X ≤ 8*U.card ∧
    ∃ p : U → Fin q → X, (∀ x, p x i = x.val) ∧
      ∀ z, i ∉ H z → ∀ x y, g (p x) z = g (p y) z

theorem exposed (P : Plan g a) (x₀ : X) (tag : Fin q → Fin h) (c : Fin h → Bits (4*a)) :
    Visible g (rejected P x₀ tag c) := by
  rintro i ⟨z,hz⟩
  obtain ⟨hi,_,hl⟩ := rejected_data hz
  let j := tag i
  let C := tint P x₀ tag j
  let U := footprint C (c j) i
  have he (x : U) : ∃ p, p i = x.val ∧ C p = c j := (mem_filter.mp x.property).2
  choose p hp hc using he
  refine ⟨U,visible_size C _ hl,fun x => vary P x₀ tag j (p x),?_,?_⟩
  · exact fun x => by simp [vary,j,hi,hp]
  intro w hw x y
  exact same_tint (rejected_data hw).2.1 ((hc x).trans (hc y).symm)

theorem prepare (P : Plan g a) (x₀ : X) {tag : Fin q → Fin h} (ht : EvenTags tag u)
    (hq : 65536 * (6*a+u+h*(8*(4*a))) ≤ q) :
    ∃ H, (∀ z, 65536 * (H z : Finset (Fin q)).card ≤ q) ∧ Visible g H := by
  have : Nonempty X := ⟨x₀⟩
  choose c hc using fun j => paint (tint P x₀ tag j) (a := 4*a) (by simp [Bits])
  exact ⟨rejected P x₀ tag c,
    fun z => (Nat.mul_le_mul_left _ (rejected_size ht hc z)).trans hq,exposed P x₀ tag c⟩

theorem partition (h u : ℕ) : ∃ tag : Fin (h*u) → Fin h, EvenTags tag u := by
  let E : Fin (h*u) ≃ Fin h × Fin u := finProdFinEquiv.symm
  let tag (i) := (E i).1
  refine ⟨tag,fun j => ?_⟩
  let V := univ.filter fun i => tag i = j
  let f (i : V) := (E i.val).2
  have hi : Function.Injective f := by
    intro i k he
    exact Subtype.ext (E.injective (Prod.ext
      ((mem_filter.mp i.property).2.trans (mem_filter.mp k.property).2.symm) he))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

end LogRank.Slice
