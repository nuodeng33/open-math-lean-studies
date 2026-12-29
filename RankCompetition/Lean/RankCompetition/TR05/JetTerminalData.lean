module

public import RankCompetition.TR05.JetIndependent

/-!
Rows obtained by measuring one radial list and the remaining motions of a complete source.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

abbrev Index (N u : ℕ) := Option (Option (Fin (u-1)) × Fin N)

def observed {N u k L : ℕ} (d : Fin (u-1) → ℕ) (G : ℕ → Fin k → ℝ) (b : Fin L → ℕ)
    (z : Index N u) (i : Fin k × Fin L) : ℝ :=
  match z with
  | none => if b i.2 = N-1 then G (N-1) i.1 else 0
  | some (none,s) => if s.val ≤ b i.2 then G (b i.2-s.val) i.1 else 0
  | some (some l,s) =>
    let m := b i.2-s.val
    if s.val ≤ b i.2 then
      (if d l + m < N then G (N-1-(d l+m)) i.1 else 0) -
      (if d l ≤ m then G (N-1-(m-d l)) i.1 else 0)
    else 0

def CanRead (N u k L : ℕ) : Prop :=
  ∃ (d : Fin (u-1) → ℕ) (G : ℕ → Fin k → ℝ) (b : Fin L → ℕ),
    Function.Injective d ∧ (∀ i, 1 ≤ d i ∧ d i + 1 < N) ∧
    (∀ i, b i < N) ∧ LinearIndependent ℝ (observed (N:=N) (u:=u) d G b)

end RankCompetition.TR05.Jet.Terminal
