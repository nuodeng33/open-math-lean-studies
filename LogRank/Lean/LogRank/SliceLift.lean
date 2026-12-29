module

public import LogRank.SliceOccurs

/-! For every family with common endpoint law, all but a two-to-the-minus-s fraction contain a large original subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {f : X → Y → Bool} {M : A → B → Bool} {T : I → B → B}

def arity (a : ℕ) := 262144*(16777216*a)

theorem allocation (ha : 0 < a) :
    65536 * (6*a+16777216*a+262144*(8*(4*a))) ≤ arity a := by
  unfold arity
  omega

omit [Nonempty Y] in
theorem select_tests [Fintype B] {g : Input s (arity a) X → B → Bool}
    {e : Query s (arity a) Y → B} (he : Includes f g e) (ha : 0 < a)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (bundle s (arity a) f)).rank+a) :
    ∃ H : B → Fin s → Finset (Fin (arity a)),
      (∀ z j, 65536*(H z j).card ≤ arity a) ∧
      ∀ j, Visible (fun x z => g (j,x) z) (fun z => H z j) := by
  let x₀ := Classical.choice ‹Nonempty X›
  obtain ⟨tag,ht⟩ := partition 262144 (16777216*a)
  have h (j : Fin s) := prepare (Classical.choice (plan (Classical.choice
    (models f he x₀ hr j)) (by unfold arity; positivity))) x₀ ht (allocation ha)
  choose H hh hv using h
  exact ⟨fun z j => H j z,fun z j => hh j z,hv⟩

def Embedded (f : X → Y → Bool) (F : Z → J → Bool) [Fintype J] (a s : ℕ) :=
  ∀ {A B I : Type} [Fintype B] [Fintype I] (M : A → B → Bool) (ℓ : Z → A) (e : J → B)
    (T : I → B → B), Common T → (∀ x y, M (ℓ x) (e y) = F x y) →
    (commMatrix M).rank ≤ (commMatrix F).rank+a →
    ∃ E : Finset I, 2^s * E.card ≤ Fintype.card I ∧
      ∀ i ∉ E, Occurs f (Translates.change (T i) M)

theorem containment (f : X → Y → Bool) (s : ℕ) (ha : 0 < a) :
    Embedded f (bundle s (arity a) f) a s := by
  intro U V K _ _ G l e T ht he hr
  let g := fun u => G (l u)
  have hg : Includes f g e := he
  obtain ⟨H,hh,hv⟩ := select_tests hg ha ((rank_pullInputs G l id).trans hr)
  refine ⟨_,exception ht hh (by unfold arity; positivity) e,fun i hi => ?_⟩
  have hn : ¬ Poor H e (T i) := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact Occurs.back (u := l) (occur hg hn hv)

end LogRank.Slice
