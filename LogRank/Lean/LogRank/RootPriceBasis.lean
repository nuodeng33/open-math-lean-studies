module

public import LogRank.PairLawAverage

/-! A column list in covariance coordinates. The representation includes zero eigenvalues. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}

/-- When the rows of the actual list are `a j * b y j`, their covariance
has eigenvalues `a j ^ 3`. We do not require a positive lower bound. -/
def Aligned (a : I → ℝ) (b : Matrix Y I ℝ) : Prop :=
  ∀ i j, mean (fun y => b y i * b y j) = if i = j then a i else 0

theorem Aligned.product (h : Aligned a b) (u v : I → ℝ) :
    mean (fun y => (∑ i, b y i * u i) * (∑ j, b y j * v j)) =
      ∑ i, a i * (u i * v i) := by
  simp only [sum_mul,mul_sum,sum_out]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j, (if i = j then a i else 0) * (v i * u j) := by
      apply sum_congr rfl
      intro j _
      rw [← h i j,← times']
      exact eq_of fun y => by ring
    _ = _ := by simp [mul_comm (v i)]

omit [Fintype I] in
theorem Aligned.input (h : Aligned a b) (i j : I) :
    mean (fun y => (a i * b y i) * (a j * b y j)) =
      if i = j then a i ^ 3 else 0 := by
  calc
    _ = a i * a j * mean (fun y => b y i * b y j) := by
      rw [← times]
      exact eq_of fun y => by ring
    _ = _ := by
      rw [h i j]
      split
      · subst j
        ring
      · ring

/-- The sum of the two-thirds powers of the nonnegative covariance eigenvalues. -/
def budget (a : I → ℝ) : ℝ := ∑ i, a i ^ 2

theorem budget_nn (a : I → ℝ) : 0 ≤ budget a :=
  sum_nonneg fun i _ => sq_nonneg (a i)

def energy (a : I → ℝ) (P : Matrix I U ℝ) := ∑ i, a i ^ 2 * (P i ⬝ᵥ P i)

def first (a : I → ℝ) (P : Matrix I U ℝ) := ∑ i, a i * (P i ⬝ᵥ P i)

def second (a : I → ℝ) (P : Matrix I U ℝ) :=
  ∑ i, a i * ∑ j, a j * (P i ⬝ᵥ P j) ^ 2

end LogRank.RootPrice
