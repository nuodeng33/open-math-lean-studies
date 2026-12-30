module

public import LogRank.LatchBasis

/-! Any prescribed small set of the other positions can be used as
a condition. The extra positions in the ordered list are filled arbitrarily. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

variable {i : Fin r} {J : Finset (Fin r)} {l : Fin r ↪ X} {D : Finset (Finset Y)}

theorem extend (ht : t+1 ≤ r) (hj : J.card ≤ t) (hi : i ∉ J) :
    ∃ e : Fin (t+1) ↪ Fin r, e 0 = i ∧ ∀ j ∈ J, ∃ z : Fin t, e z.succ = j := by
  have hs : J ⊆ ({i} : Finset (Fin r))ᶜ := by
    intro j h
    exact mem_compl.mpr fun h' => hi ((mem_singleton.mp h') ▸ h)
  obtain ⟨S,hS,hs',he⟩ := exists_subsuperset_card_eq hs hj
    (by rw [card_compl,card_singleton,Fintype.card_fin]; omega)
  let p := Fintype.equivFinOfCardEq (show Fintype.card ↥S = t by simpa using he)
  let q : Fin t ↪ Fin r := p.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hx : i ∉ Set.range q := by
    rintro ⟨z,rfl⟩
    exact (mem_compl.mp (hs' (p.symm z).property)) (mem_singleton_self _)
  let e : Fin (t+1) ↪ Fin r := ⟨Fin.cons i q,Fin.cons_injective_iff.mpr ⟨hx,q.injective⟩⟩
  refine ⟨e,rfl,fun j hj => ⟨p ⟨j,hS hj⟩,?_⟩⟩
  change (p.symm (p ⟨j,hS hj⟩)).val = j
  rw [p.symm_apply_apply]

variable [Fintype Y]

def given (f : X → Y → Bool) (l : Fin r ↪ X) (A : Finset Y)
    (J : Finset (Fin r)) (b : Fin r → Bool) :=
  A.filter fun y => ∀ j ∈ J, f (l j) y = b j

theorem shrink {v : Y → ℝ} {s : ℝ} (ha : Agrees f x A n v s) (hb : B ⊆ A) :
    Agrees f x B n v s := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨c,(Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hb))).trans hc⟩

theorem slopes (hl : Locked f D l t n) (ht : t+1 ≤ r) (hj : J.card ≤ t) (hi : i ∉ J)
    (hA : A ∈ D) (hB : B ∈ D) {v : Y → ℝ} (hv : v ∈ forms f 1) {s u : ℝ}
    {b c : Fin r → Bool} (ha : Agrees f (l i) (given f l A J b) n v s)
    (hb : Agrees f (l i) (given f l B J c) n v u) : s = u := by
  obtain ⟨e,he,hh⟩ := extend ht hj hi
  have hs (A : Finset Y) (b : Fin r → Bool) :
      Bracket.fiber f A (Fin.tail (l ∘ e)) (Fin.tail (b ∘ e)) ⊆ given f l A J b := by
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy₁,fun j h => ?_⟩
    obtain ⟨z,rfl⟩ := hh _ h
    exact hy₂ z
  have hg := hl e A hA B hB (Fin.tail (b ∘ e)) (Fin.tail (c ∘ e))
  unfold Safe at hg
  rw [Function.comp_apply,he] at hg
  exact same hg hv (shrink ha (hs A b)) (shrink hb (hs B c))

end LogRank.Latch
