module

public import LogRank.PathRate

/-! Every predictor for equal bits gives a real orthogonal gate.
Signs use the convention 1 for false and -1 for true. Gate inputs
are output letter first, input letter second. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

abbrev Bits (n : ℕ) := Word Bool n
abbrev Forecast (n : ℕ) := Fin n → Bits n → Bits n → ℝ
variable {g : Forecast n}

def Valid (g : Forecast n) :=
  (∀ i x y, g i x y ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ i x y x' y', Context i x y x' y' → g i x y = g i x' y'

def ticket (p : ℝ) (a b : Bool) := if a=b then p else 1-p
def phase (a b : Bool) : ℝ := if a && b then -1 else 1
def coin (p : ℝ) (a b : Bool) := phase a b * Real.sqrt (ticket p a b)
def network (g : Forecast n) : Stages Bool n := fun i x y => coin (g i x y)
def likelihood (g : Forecast n) (i : Fin n) (x y : Bits n) := ticket (g i x y) (x i) (y i)
def character (x y : Bits n) := ∏ i, phase (x i) (y i)

theorem ticket_nn {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (a b : Bool) :
    0 ≤ ticket p a b := by
  unfold ticket
  split
  · exact h.1
  exact sub_nonneg.mpr h.2

theorem coin_iso {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) : Iso (coin p) := by
  intro a b
  cases a <;> cases b <;>
    simp [coin,ticket,phase,Real.mul_self_sqrt h.1,
      Real.mul_self_sqrt (sub_nonneg.mpr h.2)] <;> ring

theorem coin_sq {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (a b : Bool) :
    ticket p a b = (coin p a b)^2 := by
  rw [coin,mul_pow,Real.sq_sqrt (ticket_nn h a b)]
  cases a <;> cases b <;> simp [phase]

theorem Valid.causal (h : Valid g) : Causal (network g) :=
  fun i x y x' y' hh => congrArg coin (h.2 i x y x' y' hh)

theorem same_sign (g : Forecast n) (x y : Bits n) :
    0 ≤ path (network g) x y * character x y := by
  unfold path network coin character
  rw [prod_mul_distrib,mul_right_comm,← sq]
  exact mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

end LogRank.Paths
