import LogRank.LiftSchedule
import LogRank.TagMinimum

open LogRank LogRank.Jet LogRank.Compression Matrix Finset
open scoped Classical
noncomputable section
namespace LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d m n : ℕ} {δ a b : ℝ}

def layer (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) :=
  ∑ i, ∑ l, c i * c l * (z i ⬝ᵥ z l)^j

def step (z : X → Z → ℝ) (δ : ℝ) : Prop :=
  ∀ c : X → ℝ, δ^2 * layer z c 1 ≤ layer z c 2

def binary (z : X → Z → ℝ) (δ : ℝ) : Prop :=
  ∀ l, ∃ lam : ℝ, δ ≤ |lam| ∧ ∀ i, z i l = 0 ∨ z i l = lam

theorem base (z : X → Z → ℝ) (c : X → ℝ) :
    layer z c 0 = (∑ i, c i)^2 := by
  simp only [layer,pow_zero,mul_one,sq,Finset.sum_mul_sum]

theorem next (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) :
    layer z c (j+1) = ∑ l, layer z (fun i => c i*z i l) j := by
  unfold layer
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (univ : Finset Z))]
  apply Finset.sum_congr rfl
  intro i' _
  rw [pow_succ, ← mul_assoc, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem positive (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) : 0 ≤ layer z c j := by
  induction j generalizing c with
  | zero => rw [base]; exact sq_nonneg _
  | succ j ih => rw [next]; exact Finset.sum_nonneg fun _ _ => ih _

theorem binary_step {z : X → Z → ℝ} (h : binary z δ) (hd : 0 ≤ δ) : step z δ := by
  intro c
  rw [next z c 0,next z c 1,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨x,hx,hzx⟩ := h l
  let v := fun i => c i*z i l
  change δ^2 * layer z v 0 ≤ layer z v 1
  rw [next z v 0,base]
  have hi := Finset.single_le_sum (f := fun m => layer z (fun i => v i*z i m) 0)
      (fun m _ => positive _ _ _) (Finset.mem_univ l)
  apply le_trans _ hi
  rw [base, show (∑ i, v i * z i l) = x * ∑ i, v i by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hzx i with hz|hz <;> simp [v,hz,mul_comm], mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hd (abs_nonneg _)).mpr hx |>.trans_eq (sq_abs x))
    (sq_nonneg _)

theorem propagate {z : X → Z → ℝ} (h : step z δ) (c : X → ℝ) (j : ℕ) :
    δ^2 * layer z c (j+1) ≤ layer z c (j+1+1) := by
  induction j generalizing c with
  | zero => exact h c
  | succ j ih =>
    rw [next z c (j+1),next z c (j+1+1),Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => ih _

end LetterCost
end
