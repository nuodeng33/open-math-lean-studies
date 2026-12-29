module

public import LogRank.ColumnCostProtocol

/-! Two readouts with a prescribed relative sign. Only the smaller response rank will be charged, independently in each column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

variable [Fintype I]

def glue (c : Z → ℝ) (v : I → ℝ) : Z ⊕ I → ℝ :=
  Sum.elim (√(1/2:ℝ) • c) (√(1/2:ℝ) • v)

theorem pair (b c : Z → ℝ) (u v : I → ℝ) :
    glue b u ⬝ᵥ glue c v = (b ⬝ᵥ c + u ⬝ᵥ v)/2 := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [glue,Sum.elim_inl,Sum.elim_inr]
  change ((√(1/2:ℝ) • b) ⬝ᵥ (√(1/2:ℝ) • c) +
    (√(1/2:ℝ) • u) ⬝ᵥ (√(1/2:ℝ) • v)) = _
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,Real.mul_self_sqrt
    (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

def gate (f : X → Y → Bool) (y : Y) (R : Matrix X X ℝ) :=
  Matrix.of fun x i => if f i y = f x y then R x i else 0

omit [Fintype Y] in
theorem gate_rank (f : X → Y → Bool) (y : Y) (R : Matrix X X ℝ) :
    (gate f y R).rank ≤ 2*R.rank := by
  let P := fun b : Bool => diagonal (fun i => if f i y = b then (1:ℝ) else 0)
  have he : gate f y R = P false*R*P false + P true*R*P true := by
    ext x i
    simp only [gate,P,of_apply,Matrix.add_apply,mul_diagonal,diagonal_mul]
    cases f i y <;> cases f x y <;> simp
  have hh (b : Bool) : (P b*R*P b).rank ≤ R.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [he,two_mul]
  have hn : (-(P true*R*P true)).rank ≤ (P true*R*P true).rank := by
    simpa using rank_sub 0 (P true*R*P true)
  rw [← sub_neg_eq_add]
  exact (rank_sub _ _).trans (Nat.add_le_add (hh _) (hn.trans (hh _)))

omit [Fintype Y] in
theorem signed_rank (f : X → Y → Bool) (y : Y) (R V : Matrix X X ℝ)
    (hv : ∀ x i, V x i = Paths.signed f i y * R x i) : R.rank = V.rank := by
  let D := diagonal (fun i => Paths.signed f i y)
  have h : V = R * D := by ext x i; rw [mul_diagonal,hv,mul_comm]
  have e : R = V * D := by
    ext x i
    rw [mul_diagonal,hv,mul_comm (Paths.signed f i y),mul_assoc,← sq,sign_square,mul_one]
  exact le_antisymm ((congrArg Matrix.rank e).le.trans (rank_mul_le_left _ _))
    ((congrArg Matrix.rank h).le.trans (rank_mul_le_left _ _))

end LogRank.ColumnCost
