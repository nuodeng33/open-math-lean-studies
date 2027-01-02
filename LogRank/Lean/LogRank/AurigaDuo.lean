module

public import LogRank.AurigaAlign

/-! Keep a separate diagonal frame for each summand, vanishing identically on the other. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {p : I → ℝ} {q : J → ℝ}
    {M : Matrix I (I × I) ℝ} {R : Matrix J (J × J) ℝ}

theorem block_turn [DecidableEq I] [DecidableEq J] (p : I → ℝ) (q : J → ℝ) (M : Matrix I (I × I) ℝ)
    (R : Matrix J (J × J) ℝ) :
    Exchange.turn ((diagonal (Sum.elim p q))ᵀ * Iris.block M R) =
      Iris.block (Exchange.turn ((diagonal p)ᵀ * M))
        (Exchange.turn ((diagonal q)ᵀ * R)) := by
  ext (i|i) ⟨(j|j),(k|k)⟩ <;>
    simp [diagonal_transpose,Exchange.turn,diagonal_mul,Iris.block]

theorem block_diagonal [DecidableEq I] [DecidableEq J] (p : I → ℝ) (q : J → ℝ) (M : Matrix I (I × I) ℝ)
    (R : Matrix J (J × J) ℝ) :
    diagonal (Sum.elim p q) * Iris.block M R =
      Iris.block (diagonal p * M) (diagonal q * R) := by
  ext (i|i) ⟨(j|j),(k|k)⟩ <;> simp [diagonal_mul,Iris.block]

theorem block_chain [DecidableEq I] [DecidableEq J]
    (hp : ChainBound (diagonal p) M 4) (hq : ChainBound (diagonal q) R 4) :
    ChainBound (diagonal (Sum.elim p q)) (Iris.block M R) 4 := by
  obtain ⟨A,hA,ha⟩ := hp.backward
  obtain ⟨B,hB,hb⟩ := hq.backward
  refine ⟨hp.nn,Iris.block_cost hp.forward hq.forward (by norm_num),
    Iris.block A B,?_,Iris.block_cost ha hb (by norm_num)⟩
  rw [block_turn,block_diagonal,hA,hB]

theorem null_chain [DecidableEq I] (hm : Cost M 16) :
    ChainBound (diagonal (fun _ : I => (0:ℝ))) M 4 := by
  rw [diagonal_zero]
  exact ChainBound.trivial_frame (by norm_num) (by norm_num; exact hm)

end LogRank.Auriga
