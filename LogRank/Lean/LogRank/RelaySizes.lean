module

public import LogRank.RelaySparse

/-! All three arities can be chosen polynomially in the allowed rank bit-length and the direction deficit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def positions (n : ℕ) := 4194304*(Periods.total n+1)
def arity (n : ℕ) := 64*(Periods.total n+2)+1

abbrev Source (n : ℕ) (Y : Type) := Left (n+1) (positions n) (arity n) Y
abbrev Target (n : ℕ) (X : Type) := Right (n+1) (positions n) (arity n) X

def test (f : X → Y → Bool) (n : ℕ) := outer (n+1) (positions n) (arity n) f

def cap (n : ℕ) := (n+1)*positions n*(arity n*n)

theorem grows_cap : Periods.Grows cap := by
  have hc := Periods.grows_total Periods.input
  have hp := (Periods.fixed 4194304).mul (hc.add (Periods.fixed 1))
  have hq := ((Periods.fixed 64).mul (hc.add (Periods.fixed 2))).add (Periods.fixed 1)
  exact ((Periods.input.add (Periods.fixed 1)).mul hp).mul (hq.mul Periods.input)

def toll (n : ℕ) := height (n+1)+(height (positions n)+(1+height (arity n)))

theorem parameters (n : ℕ) :
    64*(Periods.total n+2) < arity n ∧ 4194304*(Periods.total n+1) ≤ positions n :=
  ⟨Nat.lt_succ_self _,le_rfl⟩

theorem live (n : ℕ) : 0 < positions n ∧ 0 < arity n := by
  unfold positions arity
  constructor <;> positivity

theorem test_cost [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ)
    (hr : (commMatrix f).rank ≤ n) :
    (commMatrix f).rank ≤ (commMatrix (test f n)).rank ∧
    (commMatrix (test f n)).rank ≤ cap n ∧
    detCommComplexity f ≤ detCommComplexity (test f n) ∧
    detCommComplexity (test f n) ≤ toll n + detCommComplexity f := by
  obtain ⟨ht,hq⟩ := live n
  obtain ⟨hc,hd⟩ := contained f (Nat.succ_pos n) ht hq
  refine ⟨hc,(outer_rank _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)),
    hd,(outer_cost f _ ht hq).trans_eq ?_⟩
  unfold toll
  omega

end LogRank.Relay
