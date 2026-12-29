module

public import LogRank.PairBandSigned

/-! Weighted outer products encode the row blocks of the fourth moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Z] {z u v : Matrix X Z ℝ} {g h : X → ℝ}
  {P Q M : Matrix Z Z ℝ}

def outer (u v : Matrix X Z ℝ) (g : X → ℝ) : Matrix Z Z ℝ :=
  Matrix.of fun i j => mean fun x => g x * (u x i * v x j)

theorem link (u v : Matrix X Z ℝ) (g : X → ℝ) (a b : Z → ℝ) :
    a ⬝ᵥ outer u v g *ᵥ b = mean fun x => g x*((a ⬝ᵥ u x)*(b ⬝ᵥ v x)) := by
  simp only [dotProduct,mulVec,outer,of_apply,Finset.sum_mul,Finset.mul_sum,← times',← times,
    ← sum_out]
  apply eq_of
  intro x
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem price (u v : Matrix X Z ℝ) (g : X → ℝ) :
    mass (outer u v g) =
      mean (fun x => g x * (u x ⬝ᵥ outer u v g *ᵥ v x)) := by
  rw [mass_sum]
  simp only [dotProduct,mulVec,Finset.mul_sum,sum_out]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sq]
  conv => lhs; lhs; rw [outer,of_apply]
  rw [← times']
  exact eq_of fun x => by ring

theorem fourth (u v : Matrix X Z ℝ) (g : X → ℝ) :
    mass (outer u v g) = mean (fun x => mean fun y =>
      g x * g y * (u x ⬝ᵥ u y) * (v x ⬝ᵥ v y)) := by
  rw [price]
  apply eq_of
  intro x
  rw [link,← times]
  exact eq_of fun _ => by ring

theorem cs_avg (g h : X → ℝ) :
    mean (fun x => g x*h x) ^ 2 ≤ mean (fun x => g x^2) * mean (fun x => h x^2) := by
  rw [as_sum,as_sum,as_sum,div_pow,div_mul_div_comm,← sq (Fintype.card X:ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

end LogRank.PairMoment
