module

public import LogRank.AurigaSides

/-! The two diagonal frames commute with every internal diagonal of an inverse word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {p ρ k : I → ℝ} {q τ' k' : J → ℝ}
    {M : Matrix I (I × I) ℝ} {R : Matrix J (J × J) ℝ}

theorem inverse [DecidableEq I] (h : ChainBound (diagonal p) M 4)
    {w : I → ℝ} (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    ChainBound (diagonal p) (invChain M w n) (8^n) := by
  have hw' := ChainBound.diagonal_cost hw
  refine h.inverse hw' ⟨_,?_,hw'⟩ n
  ext i j
  simp only [diagonal_mul]
  by_cases hij : i = j <;> simp [hij,mul_comm]

theorem inv_pair [DecidableEq I] [DecidableEq J]
    (h₀ : ChainBound (diagonal p) M 4) (h₁ : ChainBound (diagonal q) R 4)
    (hx : Control (fun _ => True) p ρ k) (hy : Control (fun _ => True) q τ' k')
    {w : I ⊕ J → ℝ} (hw : ∀ i, |w i| ≤ 1) (n : ℕ) :
    Cost (invChain (Iris.block M R) w n) ((2^12 * 8^n)^2) ∧
    Thermo.Turns (invChain (Iris.block M R) w n)
      (Sum.elim ρ τ') (Sum.elim k k') ((2^12 * 8^n)^2) := by
  have hL := inverse (block_chain h₀ (null_chain (h₁.forward.weaken (by norm_num)))) hw n
  have hR := inverse (block_chain (null_chain (h₀.forward.weaken (by norm_num))) h₁) hw n
  refine ⟨hL.forward.weaken ?_,both hL hR (control_left hx) (control_right hy)⟩
  exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity)
    (by norm_num)) _

end LogRank.Auriga
