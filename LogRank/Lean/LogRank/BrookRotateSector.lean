module

public import LogRank.BrookRotateHead

/-! Decomposition by the set of output-support letters among all derivative sites. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

/-- Only output letters in the indicated set can occur. -/
def RowSupport (T : Matrix I (V × J) ℝ) (s : Finset I) : Prop :=
  ∀ i, i ∉ s → ∀ u, T i u = 0

variable {A : Type} [Fintype A] [DecidableEq A] {s : Finset I}

namespace Sector

def pattern (s : Finset I) (x : A → I) (a : A) : Bool := decide (x a ∈ s)

def restrict (s : Finset I) (w : A → Bool) (p : J × (A → I) → ℝ)
    (z : J × (A → I)) : ℝ :=
  if pattern s z.2 = w then p z else 0

def system (T : Matrix I (V × J) ℝ) (w : A → Bool) (a : A) : J → Matrix V I ℝ :=
  if w a then Exchange.slices T else fun _ => 0

def price (δ : ℝ) (w : A → Bool) (a : A) : ℝ := if w a then δ else 0

omit [Fintype A] [DecidableEq A] in
theorem system_bounds (ht : Cost T 1) (hr : Cost (Exchange.turn T) (δ^2))
    (hδ : 0 ≤ δ) (w : A → Bool) (a : A) :
    Exchange.Bounds (system T w a) (price δ w a) := by
  unfold system price
  split
  · exact slice_bounds ht hr hδ
  constructor
  · exact le_rfl
  · intro x
    simpa [en] using en_nn x
  intro x
  simp [en]

omit [Fintype A] [Fintype I] in
theorem pattern_update {x : A → I} {a : A} {i : I} (ha : x a ∈ s) (hi : i ∈ s) :
    pattern s (Function.update x a i) = pattern s x := by
  funext b
  by_cases h : b = a
  · subst b
    simp [pattern,ha,hi]
  simp only [pattern,Function.update_of_ne h]

theorem crossed_expansion (C : A → J → Matrix V I ℝ)
    (a : A) (p : J × (A → I) → ℝ) :
    Exchange.crossed C a p = ∑ j, ∑ l, ∑ x : A → I, ∑ i,
      p (j,x) * (Exchange.swap (C a) j l (x a) i * p (l,Function.update x a i)) := by
  rw [Exchange.crossed_form,Exchange.middle]
  simp only [Exchange.join_mul,dotProduct_sum]
  simp only [Exchange.placed,dotProduct,
    Exchange.site_mul,Exchange.atSlot,Finset.mul_sum]

end Sector
end LogRank.Square.Fast.Brook
