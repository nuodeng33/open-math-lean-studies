module

public import LogRank.BrookEmit
public import LogRank.BrookEmitScalar

/-! Masks for the direct and rotated costs of a letter tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}
open Matrix Compression

def mask (S : Finset I) (F : Finset V) (T : Matrix I (V × J) ℝ) :
    Matrix I (V × J) ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j.1 ∈ F then T i j else 0

def Turns (T : Matrix I (V × J) ℝ) (ρ : I → ℝ) (κ : V → ℝ) (C : ℝ) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ (S : Finset I) (F : Finset V),
    (∀ i ∈ S, ρ i < a) → (∀ v ∈ F, a ≤ κ v) →
      Cost (Exchange.turn (mask S F T)) (C * a^2)

def price (d : ℕ) (κ : V → ℝ) (T : Matrix I (V × Tape I h) ℝ)
    (q : FieldOf I) : ℝ :=
  ∑ v, κ v * sqMean (d+h) (emitWord T q v)

omit [Fintype I] [Fintype J] [Fintype V] in
theorem mask_on (S : Finset I) (F : Finset V) (U : Matrix I (V × J) ℝ)
    (i : I) (v : V) (j : J) :
    mask S F U i (v,j) = if i ∈ S ∧ v ∈ F then U i (v,j) else 0 := rfl

omit [Fintype I] [Fintype J] [Fintype V] in
theorem mask_support (S : Finset I) (F : Finset V) (U : Matrix I (V × J) ℝ) :
    RowSupport (mask S F U) S := by
  intro i hi u
  simp [mask,hi]

theorem mask_cost (S : Finset I) (F : Finset V) {U : Matrix I (V × J) ℝ}
    (hc : 0 ≤ C) (hu : Cost U C) : Cost (mask S F U) C := by
  intro x
  let y : V × J → ℝ := fun j => if j.1 ∈ F then x j else 0
  have hy : en y ≤ en x := by
    rw [en_sum,en_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : j.1 ∈ F
    · simp [y,hj]
    simpa [y,hj] using sq_nonneg (x j)
  refine le_trans (b := en (U *ᵥ y)) ?_
    ((hu y).trans (mul_le_mul_of_nonneg_left hy hc))
  rw [en_sum,en_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp [mask,mulVec,dotProduct,y,hi,ite_mul,mul_ite]
  simpa [mask,mulVec,dotProduct,hi] using sq_nonneg ((U *ᵥ y) i)

end LogRank.Thermo
