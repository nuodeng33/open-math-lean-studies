module

public import LogRank.PhotonRobustScalar

/-! An off-diagonal perturbation of the constant resolvent test. It needs
two averaged quadratic forms, with the two matrix factors in opposite orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick
open scoped Classical
variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}
variable {a d δ : ℝ}

private def perturb (G : Matrix I I ℝ) (x y : ℝ) := x • (1 : Matrix I I ℝ) + y • G

private theorem flip (hA : Aᵀ = A) (G : Matrix I I ℝ) :
    (A * Gᵀ).trace = (A * G).trace := by
  rw [← trace_transpose, transpose_mul, hA, transpose_transpose, trace_mul_comm]

private theorem perturb_square (hA : Aᵀ = A) (ht : A.trace = 1)
    (G : Matrix I I ℝ) (x y : ℝ) :
    (A * (perturb G x y * (perturb G x y)ᵀ)).trace =
      x^2 + 2*x*y*(A*G).trace + y^2*(A*(G*Gᵀ)).trace := by
  simp only [perturb, transpose_add, transpose_smul, transpose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    trace_add, trace_smul, smul_eq_mul, ht, flip hA G]
  ring

private theorem perturb_bound {s r v u t : ℝ} (ha : 0 < a) (hd : 0 < d) (hδ : 0 < δ)
    (ht : 0 < t) (h : d ≤ s-r) (hv : v ≤ a*δ) (hu : u ≤ a) :
    let x := 1/(1+t)
    let y := x*d/(a*(δ+t))
    1/(1+t) + (d^2/a) / ((δ+t)*(1+t)^2) ≤
    2*(x+y*s) - (x^2+2*x*y*r+y^2*v) - t*(x^2+2*x*y*s+y^2*u) := by
  intro x y
  have hx : (1+t)*x = 1 := mul_one_div_cancel (by positivity)
  have hy : a*(δ+t)*y = x*d := mul_div_cancel₀ _ (by positivity)
  have hx' : 0 < x := by dsimp only [x]; positivity
  have hy' : 0 < y := by dsimp only [y]; positivity
  calc
    _ = x + x*y*d := by
      dsimp only [x, y]
      field_simp
    _ = x + 2*x*y*d - y^2*(a*(δ+t)) := by linear_combination y * hy
    _ ≤ x + 2*x*y*(s-r) - y^2*(v+t*u) :=
      sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))
        (mul_le_mul_of_nonneg_left (by linarith only [hv,mul_le_mul_of_nonneg_left hu ht.le])
          (sq_nonneg y))
    _ = _ := by linear_combination (x+2*y*s) * hx

theorem directional (V : View A) (W : View B) (G : Matrix I I ℝ)
    (ha : 0 < a) (hd : 0 < d) (h : d^2/a ≤ δ) (hδ : δ < 1)
    (hA : A.trace = 1) (hB : B.trace = 1) (hab : ∃ c : ℝ, (c • B - A).PosSemidef)
    (hg : d ≤ (A * G).trace - (B * G).trace)
    (hu : (A * (G * Gᵀ)).trace ≤ a) (hv : (B * (Gᵀ * G)).trace ≤ a * δ) :
    d^2/a * (log (1/δ) - 1) ≤ V.val - (A * logOp W).trace := by
  have h₀ : 0 < d^2/a := by positivity
  have h₁ : Aᵀ = A := by rw [← V.rt_sq, transpose_mul, V.rt_symm]
  have h₂ : Bᵀ = B := by rw [← W.rt_sq, transpose_mul, W.rt_symm]
  rw [← cross_log V W hab]
  refine robust_scalar (lhs V W) (rhs V W) (lhs_nn V W) (rhs_nn V W)
    ((sum_lhs V W).trans hA) (support V W hab) h₀ h hδ ?_
  intro t ht
  let x := 1/(1+t)
  let y := x*d/(a*(δ+t))
  have he : (A * perturb G x y).trace = x + y*(A*G).trace := by
    simp only [perturb, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul, hA, mul_one]
  have hf : (perturb G x y)ᵀ = perturb Gᵀ x y := by
    rw [perturb, transpose_add, transpose_smul, transpose_one, transpose_smul, perturb]
  have hh := perturb_square h₂ hB Gᵀ x y
  rw [← hf, transpose_transpose, transpose_transpose, flip h₂ G] at hh
  apply le_trans _ (variational V W (perturb G x y) t ht)
  rw [he, hh, perturb_square h₁ hA]
  exact perturb_bound ha hd (h₀.trans_le h) ht hg hv hu

end LogRank.Photon
