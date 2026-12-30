module

public import LogRank.PhotonSpectrum

/-! Two local tests may overlap. The vanishing conditions remove their mixed
terms only after tracing against the relevant state. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real
open scoped Classical
variable {I : Type} [Fintype I] {A B D P Q : Matrix I I ℝ} {p q : ℝ}

private def test (P Q : Matrix I I ℝ) (y u v : ℝ) := y • (1 : Matrix I I ℝ) + u • P + v • Q

private theorem on_test (haq : A * Q = 0) (P : Matrix I I ℝ) (y u v : ℝ) :
    A * test P Q y u v = y • A + u • (A * P) := by
  simp only [test, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, haq, smul_zero, add_zero]

private theorem on_square (ha : Aᵀ = A) (h₁ : A.trace = 1) (hq : Qᵀ = Q)
    (haq : A * Q = 0) (P : Matrix I I ℝ) (y u v : ℝ) :
    (A * (test P Q y u v * test P Q y u v)).trace =
      y^2 + 2*y*u*(A*P).trace + u^2*(A*(P*P)).trace := by
  have he : Q * A = 0 := by
    simpa only [transpose_mul, ha, hq, transpose_zero] using congrArg Matrix.transpose haq
  have hx : (A * P * Q).trace = 0 := by
    rw [trace_mul_comm _ Q, ← Matrix.mul_assoc, he, Matrix.zero_mul, trace_zero]
  rw [← Matrix.mul_assoc, on_test haq, Matrix.add_mul, Matrix.smul_mul, on_test haq,
    Matrix.smul_mul]
  simp only [test, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    smul_eq_mul, hx, h₁]
  rw [Matrix.mul_assoc A P P]
  ring

private theorem inverse_cost (q p t : ℝ) :
    q^2 / (p*q + t*q) = q * (1/(p+t)) := by
  by_cases h : q = 0
  · simp [h]
  rw [← add_mul, sq, mul_div_mul_right _ _ h, one_div, div_eq_mul_inv]

private theorem two_scalar {a b c d x y t : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 < t)
    (hx : (p+t)*x = 1) (hy : (1+t)*y = 1)
    (ha : q ≤ 2*a-b) (hd : q ≤ 2*c-d) :
    q*x + (1-q)*y ≤
      2*(y+(x-y)*a) -
        (p*(y^2+2*y*(x-y)*a+(x-y)^2*b) +
          (1-p)*(y^2+2*y*(-y)*c+(-y)^2*d)) -
        t*(y^2+2*y*(x-y)*a+(x-y)^2*b) := by
  have h₀ : (p+t)*(x-y)^2+(1-p)*y^2 = x-y := by
    linear_combination (x-2*y) * hx + y * hy
  calc
    _ = y + (p+t)*(x-y)^2*q + (1-p)*y^2*q := by
      linear_combination -q * h₀
    _ ≤ y + (p+t)*(x-y)^2*(2*a-b) + (1-p)*y^2*(2*c-d) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity)))
        (mul_le_mul_of_nonneg_left hd (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _)))
    _ = _ := by
      linear_combination (2*a*(x-y)) * hx + y * hy

theorem two_test (ha : Aᵀ = A) (hd : Dᵀ = D)
    (ha₁ : A.trace = 1) (hd₁ : D.trace = 1) (hb : B = p • A + (1-p) • D)
    (hp : 0 < p) (hp' : p ≤ 1)
    (hps : Pᵀ = P) (hqs : Qᵀ = Q)
    (hap : q ≤ 2*(A*P).trace - (A*(P*P)).trace)
    (hdq : q ≤ 2*(D*Q).trace - (D*(Q*Q)).trace)
    (hdp : D*P = 0) (haq : A*Q = 0) (t : ℝ) (ht : 0 < t) :
    ∃ H : Matrix I I ℝ,
      q^2 / (p*q+t*q) + (1-q)^2 / (1-q+t*(1-q)) ≤
        2*(A*H).trace - (B*(Hᵀ*H)).trace - t*(A*(H*Hᵀ)).trace := by
  let x := 1/(p+t)
  let y := 1/(1+t)
  let H := test P Q y (x-y) (-y)
  have hs : Hᵀ = H := by
    simp only [H, test, transpose_add, transpose_smul, transpose_one, hps, hqs]
  have h₁ : (A*H).trace = y+(x-y)*(A*P).trace := by
    rw [show H = test P Q y (x-y) (-y) from rfl, on_test haq,
      trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ha₁, mul_one]
  have h₂ : (A*(H*H)).trace =
      y^2+2*y*(x-y)*(A*P).trace+(x-y)^2*(A*(P*P)).trace :=
    on_square ha ha₁ hqs haq P y (x-y) (-y)
  have h₃ : (D*(H*H)).trace =
      y^2+2*y*(-y)*(D*Q).trace+(-y)^2*(D*(Q*Q)).trace := by
    have he : H = test Q P y (-y) (x-y) := add_right_comm _ _ _
    rw [he]
    exact on_square hd hd₁ hps hdp Q y (-y) (x-y)
  refine ⟨H, ?_⟩
  rw [hs, hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, h₁, h₂, h₃, inverse_cost,
    show 1-q+t*(1-q) = 1*(1-q)+t*(1-q) by rw [one_mul], inverse_cost]
  exact two_scalar hp hp' ht (x := x) (y := y)
    (mul_one_div_cancel (by positivity)) (mul_one_div_cancel (by positivity)) hap hdq

end LogRank.Photon
