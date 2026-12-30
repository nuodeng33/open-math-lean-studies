module

public import LogRank.PhotonSpectrum
public import LogRank.PhotonProject

/-! A variational test with two different recognition rates. The common
failure outcome uses the remaining mass in the reference mixture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real
open scoped Classical

variable {I : Type} [Fintype I] {A B D P Q : Matrix I I ℝ} {p : ℝ}

private theorem moments (ha : Aᵀ = A) (ha₁ : A.trace = 1) (hpi : P * P = P)
    (hqs : Qᵀ = Q) (haq : A * Q = 0) (x y z : ℝ) :
    let H := y • (1 : Matrix I I ℝ) + (x-y) • P + (z-y) • Q
    (A*H).trace = (A*P).trace*x + (1-(A*P).trace)*y ∧
    (A*(H*H)).trace = (A*P).trace*x^2 + (1-(A*P).trace)*y^2 := by
  intro H
  have hqa : Q * A = 0 := by
    simpa only [transpose_mul, ha, hqs, transpose_zero] using congrArg Matrix.transpose haq
  have h₀ : (A*P*Q).trace = 0 := by
    rw [trace_mul_comm _ Q, ← Matrix.mul_assoc, hqa, Matrix.zero_mul, trace_zero]
  have h₁ : A*H = y • A + (x-y) • (A*P) := by
    simp only [H, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, haq, smul_zero, add_zero]
  have h₂ : A*P*P = A*P := by rw [Matrix.mul_assoc, hpi]
  constructor
  · rw [h₁, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ha₁]
    ring
  rw [← Matrix.mul_assoc, h₁, Matrix.add_mul, Matrix.smul_mul, h₁, Matrix.smul_mul]
  simp only [H, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    smul_eq_mul, h₀, h₂, ha₁]
  ring

private theorem square_value (u v t : ℝ) :
    u^2 / (v+t*u) = 2*u*(u/(v+t*u)) - (v+t*u)*(u/(v+t*u))^2 := by
  by_cases h : v + t*u = 0
  · rw [h, div_zero, div_zero]
    ring
  field_simp
  ring

theorem flex_test (ha : Aᵀ = A) (hd : Dᵀ = D) (ha₁ : A.trace = 1) (hd₁ : D.trace = 1)
    (hb : B = p • A + (1-p) • D)
    (hps : Pᵀ = P) (hpi : P * P = P) (hqs : Qᵀ = Q) (hqi : Q * Q = Q)
    (hdp : D*P = 0) (haq : A*Q = 0) (t : ℝ) :
    let a := (A*P).trace
    let d := (D*Q).trace
    let c := p*(1-a) + (1-p)*(1-d)
    ∃ H : Matrix I I ℝ, a^2 / (p*a+t*a) + (1-a)^2 / (c+t*(1-a)) =
      2*(A*H).trace - (B*(Hᵀ*H)).trace - t*(A*(H*Hᵀ)).trace := by
  intro a d c
  let x := a / (p*a + t*a)
  let y := (1-a) / (c+t*(1-a))
  let H := y • (1 : Matrix I I ℝ) + (x-y) • P + (0-y) • Q
  have hs : Hᵀ = H := by
    simp only [H, transpose_add, transpose_smul, transpose_one, hps, hqs]
  have h₁ : (A*H).trace = a*x + (1-a)*y ∧
      (A*(H*H)).trace = a*x^2 + (1-a)*y^2 := moments ha ha₁ hpi hqs haq x y 0
  have h₂ : (D*(H*H)).trace = d*0^2 + (1-d)*y^2 := by
    rw [show H = y • (1 : Matrix I I ℝ) + (0-y) • Q + (x-y) • P from add_right_comm _ _ _]
    exact (moments hd hd₁ hqi hps hdp 0 y x).2
  refine ⟨H, ?_⟩
  rw [hs, hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, h₁.1, h₁.2, h₂,
    square_value a, square_value (1-a)]
  change 2*a*x - (p*a+t*a)*x^2 + (2*(1-a)*y - (c+t*(1-a))*y^2) = _
  unfold c
  ring

end LogRank.Photon
