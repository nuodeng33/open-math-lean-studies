module

public import LogRank.AmberMass
public import LogRank.AmberKernel
public import LogRank.AmberColumns

/-! The residual lives on the old rows and is charged once per tag position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

variable [Fintype Z] [Fintype I]
variable {H : Matrix (Key Z d) I ℝ}
variable {P : Op Z d} {η : ℝ}

private theorem trans_cost
    (ht : ∀ a : Key Z d, a.val.length = d → ∀ i, H a i = 0)
    (hc : ∀ i, Cost (hankel (down Z d *ᵥ H.col i) -
      P * hankel (down Z d *ᵥ H.col i)) (en (H.col i)*η^2)) :
    Cost (block H - P*block H)ᵀ (((d:ℝ)+1)*Angle.mass H*η^2) := by
  intro x
  let A (i : I) := hankel (down Z d *ᵥ H.col i)
  let r (i : I) := (A i - P*A i)ᵀ *ᵥ x
  have hr (i : I) : en (r i) ≤ en (H.col i)*η^2 * en x :=
    (hc i).transp (mul_nonneg (en_nn _) (sq_nonneg _)) x
  have ht' : (∑ i, en (r i)) ≤ Angle.mass H*η^2 * en x := by
    rw [Square.mass_cols,sum_mul,sum_mul]
    exact sum_le_sum (fun i _ => hr i)
  have h : en ((block H - P*block H)ᵀ *ᵥ x) ≤ ((d:ℝ)+1)*(∑ i, en (r i)) := by
    conv_rhs => simp only [en_sum]
    apply charge _ (fun i b => (r i b)^2) (fun _ _ => sq_nonneg _)
    · intro b hb
      rw [read_column,block_miss H hb,zero_dotProduct]
    intro b i hb
    unfold r A
    rw [read_column,read_column,block_hit ht hb]
  exact h.trans ((mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq (by ring))

theorem marks_cost
    (ht : ∀ a : Key Z d, a.val.length = d → ∀ i, H a i = 0)
    (hc : ∀ i, Cost (hankel (down Z d *ᵥ H.col i) -
      P * hankel (down Z d *ᵥ H.col i)) (en (H.col i)*η^2)) :
    Cost ((Fold.inject d (old Z I))ᵀ * hankel (marks H) -
      P * ((Fold.inject d (old Z I))ᵀ * hankel (marks H)))
      (((d:ℝ)+1)*Angle.mass H*η^2) := by
  have h := (trans_cost ht hc).transp
    (mul_nonneg (mul_nonneg (by positivity) (Angle.mass_nn H)) (sq_nonneg _))
  rw [transpose_transpose] at h
  exact h

end LogRank.Amber
