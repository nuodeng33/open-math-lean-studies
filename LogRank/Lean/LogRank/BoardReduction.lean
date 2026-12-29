module

public import LogRank.BoardSelect

/-! Any interactive protocol for the selected changes gives a protocol for the original table, up to an additive cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}
variable {S : Finset I} {T : I → B → B}
variable [Fintype X] [Fintype Y] [Fintype B]

def overhead (r s a : ℕ) := height r + height s + 3*a + 5

theorem reduce_cost (he : Extends f g e) (hs : S.Nonempty)
    (hd : ∀ y, Dominated S (endpoint T e y))
    (hr : (bitMatrix g).rank ≤ (bitMatrix (board s f)).rank + a)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) g) c) :
    Computes f (c+overhead (bitMatrix f).rank s a) := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨.leaf false,funext fun x => isEmptyElim x,Nat.zero_le _⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    let q := representative (Function.swap f)
    let u := fun (y : Set.range (Function.swap f)) (x : X) => f x (q y)
    have hl := he.count x₀ hr
    rw [← Nat.card_eq_fintype_card] at hl
    change Nat.card (Set.range (label x₀ g)) ≤ 5^a at hl
    have hx := select x₀ g hs hd q
    have hu (U : Finset (Set.range (Function.swap f)))
        (hh : ∃ i ∈ S, ∀ y ∈ U, usable x₀ g e (T i) (q y)) :
        Computes (strip u U) (bill s a c) := by
      obtain ⟨i,hi,hh⟩ := hh
      have hc' := recover (s := s) (a := a) (c := c) (Z := ↥U) (e := e) (f := f)
        (g := g) he x₀ (T i) (hc i hi) hl (fun y : U => q y.val)
        (fun y => hh _ y.property)
      exact hc'.swap
    have ht := hx.compute (by decide) (Periods.few (column_card f))
      (Periods.select_cost _ 1) u hu
    have hq : (fun x y => u (Set.rangeFactorization (Function.swap f) y) x) = f := by
      funext x y
      exact congrFun (representative_apply _ (Set.rangeFactorization (Function.swap f) y)) x
    have ht' := ht.swap.pullInputs id (Set.rangeFactorization (Function.swap f))
    change Computes (fun x y => u (Set.rangeFactorization (Function.swap f) y) x) _ at ht'
    rw [hq] at ht'
    exact ht'.weaken
      (by unfold bill labelBits overhead;omega)

omit [Fintype X] [Fintype B] in
theorem pull_change (M : A → B → Bool) (l : Row s X → A) (t : B → B)
    (hc : Computes (Translates.change t M) c) :
    Computes (Translates.change t (fun u => M (l u))) c :=
  hc.pullInputs l id

end LogRank.Switchboard
