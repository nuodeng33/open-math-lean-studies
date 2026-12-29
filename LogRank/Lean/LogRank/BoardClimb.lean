module

public import LogRank.BoardDefect

/-! A function of oscillation two cannot have three independent rises of size one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable [DecidableEq I]

def Rise (F : (I → X) → ℝ) (i : I) : Prop :=
  ∃ x y : X, ∀ p : I → X, F (Function.update p i x) + 1 ≤ F (Function.update p i y)

def path (lo hi : I → X) (V : Finset I) (i : I) := if i ∈ V then hi i else lo i

theorem climb (F : (I → X) → ℝ) (lo hi : I → X) (V : Finset I)
    (hv : ∀ i ∈ V, ∀ p, F (Function.update p i (lo i)) + 1 ≤ F (Function.update p i (hi i))) :
    F lo + V.card ≤ F (path lo hi V) := by
  induction V using Finset.induction_on with
  | empty => simp [show path lo hi ∅ = lo by ext; simp [path]]
  | @insert i V hn ih =>
    have hl : Function.update (path lo hi V) i (lo i) = path lo hi V := by
      funext j
      by_cases h : j = i
      · subst j; simp [path,hn]
      exact Function.update_of_ne h _ _
    have hr : Function.update (path lo hi V) i (hi i) = path lo hi (insert i V) := by
      funext j
      by_cases h : j = i
      · subst j; simp [path]
      rw [Function.update_of_ne h]
      simp [path,h]
    have hh := hv i (mem_insert_self _ _) (path lo hi V)
    rw [hl,hr] at hh
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (add_le_add_left (ih (fun j hj => hv j (mem_insert_of_mem hj))) 1).trans hh

theorem two_rises (x₀ : X) (F : (I → X) → ℝ)
    (h : ∀ p, -1 ≤ F p ∧ F p ≤ 1)
    (V : Finset I) (hv : ∀ i ∈ V, Rise F i) : V.card ≤ 2 := by
  let : Nonempty X := ⟨x₀⟩
  unfold Rise at hv
  choose! lo hi hh using hv
  have ht := climb F lo hi V hh
  have he : (V.card:ℝ) ≤ 2 := by
    linarith only [(h lo).1,(h (path lo hi V)).2,ht]
  exact_mod_cast he

end LogRank.Switchboard
