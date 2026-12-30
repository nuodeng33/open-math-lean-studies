import KSFinalCcPlan

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

/-- A derivation with exact multiplicities for each orientation.
    All auxiliary operations use actual characters. -/
inductive Run (a : ℕ) : Word → Counts a → Counts a → Prop
  | nil : Run a 0 0 0
  | duo {x : Letter} : live a x → Run a (pair x) 0 0
  | pos (i : Key a) : Run a (gate i false) (delta i) 0
  | neg (i : Key a) : Run a (gate i true) 0 (delta i)
  | add {S T : Word} {p q u v : Counts a} : Run a S p q → Run a T u v →
      Run a (S+T) (p+u) (q+v)
  | erase {x : Letter} {S : Word} {p q : Counts a} :
      live a x → Run a (S+pair x) p q → Run a S p q

variable {S T : Word} {p q u v : Counts a}

theorem Run.makes (h : Run a S p q) : Makes a S := by
  induction h with
  | nil => exact .nil
  | duo _ => exact .duo _
  | pos i => exact .four false i.1.isLt _ i.2.isLt
  | neg i => exact .four true i.1.isLt _ i.2.isLt
  | add _ _ h1 h2 => exact .add h1 h2
  | erase _ _ ih => exact .cancel _ ih

theorem Run.plan (h : Run a S p q) : Plan S p q := by
  induction h with
  | nil => exact plan_pad .nil
  | duo he => exact plan_pad (.duo he)
  | pos i => rw [Plan,(output_one i).1];exact Compatible.refl _ _
  | neg i => rw [Plan,(output_one i).2];exact Compatible.refl _ _
  | add _ _ h1 h2 => exact h1.add h2
  | erase he _ ih => exact ih.cancel (.duo he)

theorem Run.scale (h : Run a S p q) (n : ℕ) :
    Run a (n • S) (n • p) (n • q) := by
  induction n with
  | zero => simp only [zero_smul];exact .nil
  | succ n ih => simp only [succ_nsmul];exact .add ih h

theorem Run.total {ι : Type} [Fintype ι] {W : ι→Word} {P Q : ι → Counts a}
    (h : ∀ i, Run a (W i) (P i) (Q i)) : Run a (∑ i, W i) (∑ i, P i) (∑ i, Q i) := by
  classical
  have he : ∀ s : Finset ι, Run a (∑ i∈s,W i) (∑ i∈s,P i) (∑ i∈s,Q i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact .nil
    | @insert i t hi ih => simp only [Finset.sum_insert hi];exact .add (h i) ih
  exact he Finset.univ

end CellCost
end
end KSFinal
