module

public import LogRank.GaussianChart
public import LogRank.OneSidedCube
public import LogRank.MatrixShrink
public import LogRank.Criteria

/-! Coordinates of the opposite-color indicator on the original table.
Both factors have entries in the closed unit interval in absolute value. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {n r m : ℕ} {a t c : ℝ} {z : X → Z → ℝ} {x : X} {f : X → Y → Bool} {w : Bool}
    {F : Matrix X I ℝ} {V : Y → I → ℝ} {A : X → Matrix X I ℝ}

private theorem small {d : ℕ} {u : Fin d → ℝ} (h : Saddle.unit u) (hd : d ≤ n) :
    en u ≤ n := by
  rw [en_sum]
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans
  · simpa using (show (d:ℝ) ≤ n by exact_mod_cast hd)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem coordinates (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ n) (w : Bool) :
    ∃ (I : Type) (_ : Fintype I) (F : Matrix X I ℝ) (V : Y → I → ℝ),
      Fintype.card I ≤ n ∧ (∀ i, en (F i) ≤ n) ∧ (∀ y, en (V y) ≤ n) ∧
      ∀ i y, F i ⬝ᵥ V y = if f i y = w then 0 else 1 := by
  let M := colorMatrix f (!w)
  have hd : M.rank ≤ n :=
    (color_rank_le _ _).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hm (i y) : |M i y| ≤ 1 := by
    unfold M
    cases w <;> cases h : f i y <;> simp [h]
  obtain ⟨D⟩ := Charts.chart M
  refine ⟨Fin M.rank,inferInstance,Matrix.of D.row,D.col,
    by rw [Fintype.card_fin]; exact hd,fun i => small (D.small i) hd,
    fun y => small (D.polar hm y).1 hd,?_⟩
  intro i y
  apply (D.value i y).trans
  unfold M
  cases w <;> cases h : f i y <;> simp [h]

end LogRank.Torch
