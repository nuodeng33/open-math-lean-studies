module

public import RankCompetition.TR05.JetTerminalData

/-!
A finite polynomial frame and a single extra column after a common right projection.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

def frame {N u k L : ℕ} (W : Option (Fin (u-1)) → ℕ → Fin k → ℝ)
    (e : Fin k → ℝ) (b : Fin L → ℕ) (z : Index N u) (i : Fin k × Fin L) : ℝ :=
  match z with
  | none => if b i.2 = N-1 then e i.1 else 0
  | some (a,s) => if s.val ≤ b i.2 then W a (b i.2-s.val) i.1 else 0

def HasFrame (N u k L : ℕ) : Prop :=
  ∃ (len : Option (Fin (u-1)) → ℕ) (W : Option (Fin (u-1)) → ℕ → Fin k → ℝ)
    (e : Fin k → ℝ) (b : Fin L → ℕ),
    (∀ a, 1 ≤ len a) ∧ (∑ a, len a) < N ∧ (∀ a m, len a ≤ m → W a m = 0) ∧
    (∀ i, b i < N) ∧ LinearIndependent ℝ (frame (N:=N) (u:=u) W e b)

namespace Scalar

/-- Pack a vector coefficient into a scalar degree. -/
def digit {u : ℕ} : Option (Fin (u-1)) → ℕ
  | none => 0
  | some i => i.val + 1

def word {u : ℕ} (a : Option (Fin (u-1))) (m : ℕ) : ℕ :=
  m*u + digit (u:=u) a

/-- In row i the main scalar degree is i, and the optional second degree is k+i. -/
def entries (u k : ℕ) (a : Option (Fin (u-1))) (m : ℕ) (i : Fin k) : ℝ :=
  (if word (u:=u) a m = i.val then 1 else 0) +
  (if i.val+1 < u ∧ word (u:=u) a m = k+i.val then 1 else 0)

def lengths (u k : ℕ) (a : Option (Fin (u-1))) : ℕ :=
  (k+u-2-digit (u:=u) a)/u+1

def extra (k : ℕ) (i : Fin k) : ℝ := if i.val+1 = k then 1 else 0

def shift (u k j : ℕ) : ℕ := (j*k-1)/u

def base (u k j : ℕ) : ℕ := shift u k j * u

def reading (N u k L : ℕ) (j : Fin L) : ℕ := N-1-shift u k j.val

end Scalar
end RankCompetition.TR05.Jet.Terminal
