module

public import LogRank.PanelProbability

/-! Even grids are sampled with replacement. Changing the convention for signs
has no effect on an even grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


abbrev Word (n q : ℕ) := Leaf n → Fin q → Bool

def address (n q : ℕ) (x : Word n q) (y : Label n q) := tree n (fun i => x i (y i))

def overlap (c : Rows t n q) (i : Fin t) : Finset (Leaf n) :=
  univ.filter fun j => ∃ h : Fin t, h ≠ i ∧ c h j = c i j

def hits (c : Rows t n q) := ∑ i, (overlap c i).card

def productMean [Fintype X] (f : X → Y → Bool) (c : Fin t → Y) : ℝ :=
  avg fun x => ∏ i, sign (f x (c i))

def moment [Fintype X] [Fintype Y] (f : X → Y → Bool) (t : ℕ) :=
  avg fun c : Fin t → Y => (productMean f c)^t

theorem moment_grid [Fintype X] [Fintype Y] (f : X → Y → Bool) (t : ℕ) :
    moment f t = avg fun c : Fin t → Y => avg fun a : Fin t → X =>
      ∏ i, ∏ j, sign (f (a i) (c j)) := by
  unfold moment
  congr 1
  funext c
  rw [avg_pi (I := Fin t) (fun _ x => ∏ j, sign (f x (c j))),prod_const,card_univ,
    Fintype.card_fin]
  rfl

end LogRank.ParityGrid
