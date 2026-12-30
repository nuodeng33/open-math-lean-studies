module

public import LogRank.TileReply

/-! Deterministic alternating messages with the next party as decoder. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

/-- An alternating deterministic protocol. The list specifies bit
budgets in temporal order. The party to speak next reads out the
answer when the list is exhausted. A message may waste some bits. -/
inductive Play : {X Y : Type} → List ℕ → (X → Y → Bool) → Prop
  | done {X Y : Type} {f : X → Y → Bool} (out : X → Bool)
      (he : ∀ x y, out x = f x y) : Play [] f
  | send {X Y : Type} {f : X → Y → Bool} {w : ℕ} {l : List ℕ}
      (first : X → Fin (2^w)) (g : Fin (2^w) → Y → X → Bool)
      (next : ∀ i, Play l (g i)) (he : ∀ x y, g (first x) y x = f x y) :
      Play (w::l) f

variable {l : List ℕ}

theorem Play.pull (h : Play l f) (p : U → X) (q : V → Y) :
    Play l (fun i j => f (p i) (q j)) := by
  induction h generalizing U V with
  | done out he => exact Play.done (out ∘ p) (fun i j => he (p i) (q j))
  | send f g _ he ih =>
    exact Play.send (f ∘ p) (fun a i j => g a (q i) (p j)) (fun a => ih a q p)
      (fun i j => he (p i) (q j))

theorem Play.const (l : List ℕ) (b : Bool) :
    Play l (fun (_ : X) (_ : Y) => b) := by
  induction l generalizing X Y with
  | nil => exact Play.done (fun _ => b) (fun _ _ => rfl)
  | cons w l ih =>
    exact Play.send (fun _ => 0) (fun _ _ _ => b) (fun _ => ih) (fun _ _ => rfl)

end LogRank.Turns
