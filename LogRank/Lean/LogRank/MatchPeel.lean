module

public import LogRank.MatchResidual

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {g : ℕ} {H L : Type} [Fintype H] [Fintype L] {v : H → ℝ} {w : L → ℝ}
  {E : Matrix H L ℝ} {J : Finset (Fin (g+1))}

omit [Fintype L] in
theorem lower_rows (hv : v ⬝ᵥ v = 1) (he : Eᵀ *ᵥ v = 0) (h0 : 0 ∉ J)
    (w : L → ℝ) (x : Fin g → H) (y : Fin (g+1) → L) :
    (∑ a, v a * sym (residual v w E J) (cons a x,y)) =
      fraction J * av (fun σ : Perm (Fin g) =>
        ∑ a, v a * shuffle (fun z => residual v w E J (cons a (x ∘ σ),z)) y) := by
  let F := residual v w E J
  let R := residual v w E (dropZero J)
  have h (s : Fin g → H) (t : Fin (g+1) → L) :
      (∑ a, v a * F (cons a s,t)) = w (t 0) * R (s,tail t) := by
    have h' (a : H) : F (cons a s,t) = v a * w (t 0) * R (s,tail t) := by
      simpa only [cons_tail] using residual_front v w E h0 a (t 0) s (tail t)
    simp_rw [h', ← mul_assoc, ← sum_mul]
    change (v ⬝ᵥ v) * w _ * R _ = _
    rw [hv, one_mul]
  trans fraction J * av (fun τ : Perm (Fin (g+1)) =>
    av (fun σ : Perm (Fin g) => ∑ a, v a * F (cons a (x ∘ σ), y ∘ τ)))
  · simp_rw [sym_comm]
    simp only [shuffle]
    rw [sum_av, ← av_smul]
    apply av_congr
    intro τ
    change (∑ a, v a * shuffle (fun z => residual v w E J (z,y ∘ τ)) (cons a x)) = _
    rw [lower_residual v w hv he h0]
    simp_rw [h, av_smul]
    rw [mul_assoc]
    rfl
  · congr 1
    rw [av_comm]
    apply av_congr
    intro σ
    exact (sum_av v (fun a (τ : Perm (Fin (g+1))) => F (cons a (x ∘ σ),y ∘ τ))).symm

theorem peel (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0) (h0 : 0 ∉ J)
    (x : Fin g → H) (y : Fin g → L) :
    (∑ a, ∑ b, v a * w b * sym (residual v w E J) (cons a x,cons b y)) =
      fraction J ^ 2 * sym (residual v w E (dropZero J)) (x,y) := by
  let R := residual v w E (dropZero J)
  have hswap (s : Fin (g+1) → H) (t : Fin (g+1) → L) :
      residual v w E J (s,t) = residual w v Eᵀ J (t,s) := residual_swap _ _ _ _ _ _
  have hs (s : Fin (g+1) → H) :
      (∑ b, w b * shuffle (fun t => residual v w E J (s,t)) (cons b y)) =
      fraction J * v (s 0) * av (fun τ : Perm (Fin g) => R (tail s, y ∘ τ)) := by
    simp_rw [hswap]
    rw [lower_residual w v hw (by rw [transpose_transpose]; exact hf) h0]
    apply congrArg (fraction J * v (s 0) * ·)
    apply av_congr
    intro σ
    exact (residual_swap v w E _ _ _).symm
  have hh (σ : Perm (Fin g)) :
      (∑ b, w b * ∑ a, v a * shuffle
          (fun t => residual v w E J (cons a (x ∘ σ), t)) (cons b y)) =
      fraction J * av (fun τ : Perm (Fin g) => R (x ∘ σ,y ∘ τ)) := by
    simp_rw [mul_sum, mul_left_comm (w _) (v _)]
    rw [sum_comm]
    simp_rw [← mul_sum, hs, cons_zero, tail_cons]
    simp_rw [mul_assoc, mul_left_comm (v _) (fraction J), ← mul_assoc (v _) (v _),
      ← mul_sum, ← sum_mul]
    change fraction J * ((v ⬝ᵥ v) * _) = _
    rw [hv, one_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, mul_left_comm (v _) (w _), ← mul_sum, lower_rows hv he h0,
    mul_left_comm (w _) (fraction J), ← mul_sum]
  rw [sum_av]
  simp_rw [hh, av_smul]
  rw [sq, mul_assoc]
  rfl

theorem step_mass (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0) (h0 : 0 ∉ J) :
    mass (sym (residual v w E J)) =
      fraction J ^ 2 * mass (sym (residual v w E (dropZero J))) := by
  rw [mass_sym, mass_sym, dotProduct, dotProduct, sum_words_cons, Fintype.sum_prod_type]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← peel hv hw he hf h0 x y]
  simp only [mul_sum, residual_front v w E h0]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

end LogRank.Match
