module

public import LogRank.RootTableLine

/-! Zero covariance coordinates vanish pointwise on the selected domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

def line (w : I → ℝ) : Matrix I (Fin 1) ℝ := Matrix.of fun i _ => w i

omit [Fintype X] [Fintype Y] in
theorem undo {y : Y} (hy : y ∈ T) (i : I) :
    coeff z T y i * RootPrice.roots (StatePick.view z T) i = mode z T y i := by
  unfold coeff
  by_cases h : RootPrice.roots (StatePick.view z T) i = 0
  · have he := cov z T i i
    rw [RootSelect.diag,diagonal_apply_eq,← RootPrice.cube,h,zero_pow (by decide : (3:ℕ) ≠ 0),
      Moment.avg] at he
    have hn : (T.card:ℝ) ≠ 0 := (StatePick.card_pos ⟨y,hy⟩).ne'
    have hz : ∑ k ∈ T, mode z T k i * mode z T k i = 0 :=
      (div_eq_zero_iff.mp he.symm).resolve_right hn
    have hu := (single_le_sum (f := fun k => mode z T k i * mode z T k i)
      (fun k _ => mul_self_nonneg _) hy).trans_eq hz
    have hd : mode z T y i = 0 := by nlinarith
    simp [hd]
  exact div_mul_cancel₀ _ h

omit [Fintype X] [Fintype Y] in
theorem zero_price {y : Y} (hy : y ∈ T) (w : I → ℝ) :
    pays z T (line w) 1 (fun _ _ => 0) y = (mode z T y ⬝ᵥ w)^2 := by
  simp only [pays,RootPrice.price,dotProduct,Fintype.sum_unique,Pi.sub_apply,
    RootPrice.imageVec,RootPrice.frame,undo (z := z) hy,line,of_apply]
  simp [pow_two]

end LogRank.RootTable
