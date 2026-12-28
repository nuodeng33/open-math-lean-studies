module

public import LogRank.TwiceResult

/-! Damping determines which measurement orders still need a probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
open Grade
variable {X : Type} {n D N G : ℕ} {a L R ε : ℝ}

def Need (k : ℕ) (L ε : ℝ) (n : ℕ) := ε < (2*(k:ℝ)/L)^(2*n)

def Screen [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (q : Key Z d → ℝ) (k : ℕ) (L ε : ℝ) :=
  ∀ n, 1 ≤ n → n ≤ 2*k → Need k L ε n → ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ pos w G z x) → en (Square.read H q n) ≤ ε^2*(1+Angle.mass H)

def EvenTest [Fintype Z] (z : X → Z → ℝ) (x : X)
    (q : Key Z d → ℝ) (k : ℕ) (L ε : ℝ) :=
  ∀ s, 1 ≤ s → s ≤ k → Need k L ε (s+s) → ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) → en (Square.read H q (s+s)) ≤ ε^2*(1+Angle.mass H)

end LogRank.Horizon
