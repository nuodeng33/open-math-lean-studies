module

public import LogRank.TurnsFlexible

/-! Speaker changes in the original binary trees, including the final answer bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

/-- Start with the indicated party (false for the row player) and
charge one whenever the speaker changes along the path. -/
def changes (side : Bool) : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => (if side then 1 else 0) +
      max (changes false (next false)) (changes false (next true))
  | .sendRight _ next => (if side then 0 else 1) +
      max (changes true (next false)) (changes true (next true))

/-- With the first speaker free, count actual changes on a longest
alternating path. The initial speaker is set by the root. -/
def switches (P : Protocol X Y) : ℕ := min (changes false P) (changes true P)

theorem switches_le (P : Protocol X Y) : switches P ≤ changes false P :=
  min_le_left _ _

theorem flip (P : Protocol X Y) : ∃ Q : Protocol Y X, Q.eval = Function.swap P.eval ∧
    Q.depth = P.depth ∧ ∀ side, changes side Q = changes (!side) P := by
  induction P with
  | leaf b => exact ⟨Protocol.leaf b,rfl,rfl,fun _ => rfl⟩
  | sendLeft g next ih =>
    choose t he hd hc using ih
    refine ⟨Protocol.sendRight g t,?_,by simp only [Protocol.depth,hd],?_⟩
    · funext y x
      simp only [Protocol.eval,he,Function.swap]
    intro side
    cases side <;> simp [changes,hc]
  | sendRight g next ih =>
    choose t he hd hc using ih
    refine ⟨Protocol.sendLeft g t,?_,by simp only [Protocol.depth,hd],?_⟩
    · funext y x
      simp only [Protocol.eval,he,Function.swap]
    intro side
    cases side <;> simp [changes,hc]

end LogRank.Turns
