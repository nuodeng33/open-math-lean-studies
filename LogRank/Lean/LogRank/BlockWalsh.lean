module

public import LogRank.BlockAlphabet

/-! Product Walsh characters on a square of four-letter coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def phi (z x : Square n) : ℝ := ∏ i, ∏ j, atom (z i j) (x i j)

def origin (n : ℕ) : Square n := fun _ _ => quiet

theorem phi_origin (x : Square n) : phi (origin n) x = 1 := by
  simp [phi,origin,atom_quiet]

theorem factor_square (f : Fin n → Fin n → Letter → ℝ) :
    (∑ z : Square n, ∏ i, ∏ j, f i j (z i j)) = ∏ i, ∏ j, ∑ s, f i j s := by
  simp_rw [Fintype.prod_sum]

theorem orthogonal (x y : Square n) :
    ∑ z, phi z x * phi z y = if x = y then (Fintype.card (Square n) : ℝ) else 0 := by
  let f (i j : Fin n) (s : Letter) := atom s (x i j) * atom s (y i j)
  have h₀ : ∑ z, phi z x * phi z y = ∏ i, ∏ j, ∑ s, f i j s := by
    rw [← factor_square f]
    simp only [f,phi,prod_mul_distrib]
  rw [h₀]
  simp only [f,atom_sum]
  by_cases he : x = y
  · subst y
    simp [Square,Letter]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (ite_eq_right hj))

end LogRank.BlockLift
