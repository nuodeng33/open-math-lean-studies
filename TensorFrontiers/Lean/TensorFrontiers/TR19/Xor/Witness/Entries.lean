module

public import TensorFrontiers.TR19.Xor.Witness.Counts
public import TensorFrontiers.TR19.Small.Octonion.Norm

/-!
# Signed XOR entries and their squared masses

The signs are those of right-nested multiplication of basis octonions,
starting with the identity on the empty tuple. Each coefficient can be
computed separately, without forming the whole tensor.
-/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.TR19.Small.Octonion

namespace TensorFrontiers.TR19.Xor

def digit (i : ℕ) : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩

def entry : (d : ℕ) → (n : Fin d → ℕ) → Fin 8 → Index n → ℤ
  | 0, _, j, _ => if j = 0 then 1 else 0
  | d + 1, n, j, a =>
    let k := source j (a 0).val
    sign (digit (a 0).val) k * entry d (fun i => n i.succ) k (fun i => a i.succ)

variable {d : ℕ}

/-- Real tensor in coordinate j of the signed multiplication. -/
def tensor (n : Fin d → ℕ) (j : Fin 8) : Tensor n :=
  fun a => (entry d n j a : ℝ)

theorem tensor_cons (n : Fin (d+1) → ℕ) (j : Fin 8) (i : Fin (n 0))
    (a : Index (fun k : Fin d => n k.succ)) :
    tensor n j (Fin.consEquiv (fun k => Fin (n k)) (i,a)) =
      (sign (digit i.val) (source j i.val) : ℝ) *
        tensor (fun k : Fin d => n k.succ) (source j i.val) a := by
  simp [tensor, entry]

/-- The sign of each entry disappears on squaring. -/
theorem tensor_mass (n : Fin d → ℕ) (j : Fin 8) :
    frobSq n (tensor n j) = (counts d n j : ℝ) := by
  induction d generalizing j with
  | zero =>
    by_cases hj : j = 0 <;> simp [frobSq, tensor, entry, Index, hj]
  | succ d ih =>
    rw [frobSq, ← (Fin.consEquiv (fun k => Fin (n k))).sum_comp, Fintype.sum_prod_type,
      counts_succ, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [tensor_cons, mul_pow, sign_sq, one_mul]
    exact ih _ _

theorem tensor_step (n : Fin (d+1) → ℕ) (j : Fin 8) (x : Inputs n) :
    contract n (tensor n j) x = ∑ i : Fin (n 0), x 0 i *
      ((sign (digit i.val) (source j i.val) : ℝ) *
        contract (fun k : Fin d => n k.succ)
          (tensor (fun k : Fin d => n k.succ) (source j i.val))
          (fun k => x k.succ)) := by
  rw [contract, ← (Fin.consEquiv (fun k => Fin (n k))).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [contract, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [tensor_cons, Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring

end TensorFrontiers.TR19.Xor
