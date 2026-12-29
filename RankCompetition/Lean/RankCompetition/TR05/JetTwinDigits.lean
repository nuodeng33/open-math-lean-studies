module

public import RankCompetition.TR05.JetDuoData
public import Mathlib.Algebra.BigOperators.Fin

/-!
A packed natural number gives the two positive lengths of every row in order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check

open Duo

def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => each f n && f n

theorem all {f : ℕ → Bool} (he : each f n = true) (i : ℕ) (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,h⟩ := Bool.and_eq_true_iff.mp he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
    · exact ih hl ht
    exact h

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n+f n

theorem mass (f : ℕ → ℕ) (n : ℕ) :
    ∑ i : Fin n, f i = total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,total]
    exact congrArg (· + f n) ih

def forward (n k i : ℕ) := if i+k<n then i+k else i+k-n

def head (w i : ℕ) := (w >>> (16*i)) % 256
def tail (w i : ℕ) := (w >>> (16*i+8)) % 256
def size (w i : ℕ) := head w i + tail w i

def localTest (a b n r w k i : ℕ) : Bool :=
  let j := forward n k i
  let t := forward n 1 j
  decide (0 < head w i) && decide (0 < tail w i) &&
    decide (size w i + size w (forward n 1 i) ≤ a) &&
    ((decide (tail w i + size w t ≤ a) && decide (tail w i+size w j+size w t ≤ b)) ||
      decide (size w t+head w j+tail w i+1 ≤ a)) &&
    decide (r-size w t + ((head w j-1)^2+2*head w j*tail w j) + (tail w i-1)^2 ≤
      (a-size w t)*(b-size w t))

def relay (a b n r w k : ℕ) : Bool :=
  decide (0 < k) && decide (1+k<n) && decide (2*n < r) && (total (size w) n == r) &&
    each (localTest a b n r w k) n

end Check

end RankCompetition.TR05.Jet.Twin
