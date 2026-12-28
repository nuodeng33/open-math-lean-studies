module

public import LogRank.TagMarks

/-! Rows joining each new univariate interpolation to the original two-valued column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)

abbrev Extra (X J : Type) (k : ℕ) := X ⊕ (J × Fin (k+1))

def tagged [DecidableEq J] (M : Marks J p k θ) (z : X → Z → ℝ) (L t : ℝ) :
    Extra X J k → (Z ⊕ J) → ℝ
  | .inl i => Sum.elim (z i) 0
  | .inr (j,i) => L • Sum.elim (M.a j) (Pi.single j (M.w j i / t))

variable [DecidableEq J] {z : X → Z → ℝ} {x : X}

theorem anchor (hx : z x = 0) : tagged M z L t (.inl x) = 0 := by
  funext i
  cases i <;> simp [tagged,hx]

theorem old_scaled (z : X → Z → ℝ) (i : X) (c L t : ℝ) :
    c • tagged M z L t (.inl i) = Sum.elim (c • z i) 0 := by
  funext j
  cases j <;> simp [tagged]

theorem extra_scaled (z : X → Z → ℝ) (hL : L ≠ 0) (t : ℝ) (j : J) (i : Fin (k+1)) :
    L⁻¹ • tagged M z L t (.inr (j,i)) = Sum.elim (M.a j) (Pi.single j (M.w j i/t)) := by
  rw [tagged,inv_smul_smul₀ hL]

omit [DecidableEq J] in
theorem corr_old [Fintype J] (t : ℝ) (a : Z → ℝ) :
    Jet.eval (Sum.elim a (0 : J → ℝ)) ⬝ᵥ correction M t = 0 := by
  rw [← eval_down,down_corr,dotProduct_zero]

theorem corr_tag [Fintype J] (hd : k ≤ d) (ht : t ≠ 0) (j : J) (i : Fin (k+1)) :
    Jet.eval (Sum.elim (M.a j) (Pi.single j (M.w j i/t))) ⬝ᵥ correction M t =
      (M.f j).eval (M.w j i) := by
  rw [correction,dotProduct_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [mark_eval ((M.bound j).trans hd)]
    simp only [Sum.elim_inr,Pi.single_eq_same,mul_div_cancel₀ _ ht]
  intro l _ hl
  rw [mark_eval ((M.bound l).trans hd)]
  simp only [Sum.elim_inr,Pi.single_eq_of_ne hl,mul_zero,M.zero]

end LogRank.NilTest
