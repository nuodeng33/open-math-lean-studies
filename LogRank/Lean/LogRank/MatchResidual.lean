module

public import LogRank.MatchWeight
public import LogRank.MatchLower

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {g : ℕ} {H L : Type}

/-- Positions in J carry the residual. The remaining positions carry the unit pair. -/
def residual (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (J : Finset (Fin g)) : Tensor H L g :=
  fun z => ∏ i, if i ∈ J then E (z.1 i) (z.2 i) else v (z.1 i) * w (z.2 i)

def dropZero (J : Finset (Fin (g+1))) : Finset (Fin g) :=
  univ.filter fun i => i.succ ∈ J

@[simp] theorem dropZero_mem (i : Fin g) (J : Finset (Fin (g+1))) :
    i ∈ dropZero J ↔ i.succ ∈ J := by
  simp [dropZero]

theorem dropZero_card {J : Finset (Fin (g+1))} (h0 : 0 ∉ J) :
    (dropZero J).card = J.card := by
  have h : (dropZero J).map (Fin.succEmb g) = J := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [h0]
    simp
  exact (card_map (Fin.succEmb g)).symm.trans (congrArg Finset.card h)

theorem residual_swap (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (J : Finset (Fin g)) (x : Fin g → H) (y : Fin g → L) :
    residual v w E J (x,y) = residual w v Eᵀ J (y,x) := by
  simp only [residual, transpose_apply, mul_comm]

theorem residual_front (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    {J : Finset (Fin (g+1))} (h0 : 0 ∉ J)
    (a : H) (b : L) (x : Fin g → H) (y : Fin g → L) :
    residual v w E J (cons a x,cons b y) =
      v a * w b * residual v w E (dropZero J) (x,y) := by
  simp only [residual, Fin.prod_univ_succ, h0, ite_false, cons_zero, cons_succ, dropZero_mem]

private theorem residual_factor (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (J : Finset (Fin g)) (x : Fin g → H) (y : Fin g → L) :
    residual v w E J (x,y) =
      (∏ i, if i ∈ J then 1 else w (y i)) *
      (∏ i, if i ∈ J then E (x i) (y i) else v (x i)) := by
  rw [residual, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [hi, mul_comm]

theorem lower_residual [Fintype H] (v : H → ℝ) (w : L → ℝ)
    {E : Matrix H L ℝ} (hv : v ⬝ᵥ v = 1) (he : Eᵀ *ᵥ v = 0)
    {J : Finset (Fin (g+1))} (h0 : 0 ∉ J)
    (x : Fin g → H) (y : Fin (g+1) → L) :
    (∑ a, v a * shuffle (fun z => residual v w E J (z,y)) (cons a x)) =
      fraction J * w (y 0) * shuffle (fun z =>
        residual v w E (dropZero J) (z, tail y)) x := by
  let f (i : Fin (g+1)) : H → ℝ := if i ∈ J then fun a => E a (y i) else v
  let c : ℝ := ∏ i, if i ∈ dropZero J then 1 else w (y i.succ)
  have ho (i : Fin (g+1)) (hi : i ∈ J) : v ⬝ᵥ f i = 0 := by
    rw [dotProduct_comm]
    simpa only [f, hi, ite_true, mulVec, transpose_apply, Pi.zero_apply] using
      congrFun he (y i)
  have hp (i : Fin (g+1)) (hi : i ∉ J) : f i = v := by simp [f, hi]
  have hF (z : Fin (g+1) → H) :
      residual v w E J (z,y) = (w (y 0) * c) * ∏ i, f i (z i) := by
    rw [residual_factor, Fin.prod_univ_succ]
    simp only [h0, ite_false, c, dropZero_mem, f, ite_apply]
  have hG (z : Fin g → H) :
      residual v w E (dropZero J) (z,tail y) = c * ∏ i, f i.succ (z i) := by
    rw [residual_factor]
    simp only [c, dropZero_mem, f, ite_apply, tail]
  simp_rw [hF, hG, shuffle_smul]
  have h := lower_product J h0 v hv f ho hp x
  unfold lower at h
  simp_rw [mul_left_comm (v _) (w (y 0) * c), ← mul_sum, h]
  ring

end LogRank.Match
