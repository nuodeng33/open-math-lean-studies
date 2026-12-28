module

public import LogRank.TagResult

/-! A two-slot test with a fixed number of look-ahead coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}

/-- Keep only splits with both subwords nonempty. -/
def interior [Fintype Z] (u : Key Z k → ℝ) : Op Z k :=
  Matrix.of fun a b =>
    if a = empty Z k ∨ b = empty Z k then 0 else Square.slice u a b

/-- Read the concatenation before imposing either constant-coordinate constraint. -/
def joined (h : k+k ≤ D) (v : Key Z D → ℝ) : Op Z k :=
  Matrix.of fun a b => v ⟨a.val ++ b.val,by
    rw [List.length_append]
    exact (Nat.add_le_add a.property b.property).trans h⟩

end LogRank.PairTest
