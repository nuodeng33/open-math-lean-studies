module

public import LogRank.MicaRank

/-! Convert a packet score at a matrix covariance to the actual weighted word readings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nimbus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}
open Mica
variable {A B C : Op Z h} {M D t R₀ R₁ : ℝ} {m l : ℕ}

omit [Fintype I] in
theorem factor_scale (t : ℝ) (A : Matrix I I ℝ) (s : ℕ) :
    factor (t • A) s = (t^s) • factor A s := by
  ext x y
  simp [factor,prod_mul_distrib]

theorem read_gram (A B : Op Z h) (g : Key Z h → ℝ) (s : ℕ) :
    Mica.energy (A*Aᵀ) (read B g s) = en (read (B*A) g s) := by
  have he : read (B*(A*Aᵀ)) g s = factor (A*Aᵀ) s *ᵥ read B g s := by
    rw [read_reshape,transpose_mul,transpose_transpose]
  rw [Mica.energy,← he,en,read_adjoint B,read_adjoint (B*A)]
  simp only [transpose_mul,Matrix.mul_assoc]

theorem packet_gram (hu : central u) (he : kernel u * B = A)
    (g : Key Z h → ℝ) (α : ℝ) (n : ℕ) :
    Mica.energy ((2:ℝ) • (A*Aᵀ)) ((physicalPacket (√(h:ℝ)*α) g).form n) =
      (2*(h:ℝ))^(n+1) * (α^(2*(n+1))*en (read (down Z h * A) g (n+1))) := by
  have hc : Brook.letter (1 : Op Z h) * A = down Z h * A := by
    rw [Brook.letter_eq,Matrix.mul_one,Matrix.mul_assoc,← he,← Matrix.mul_assoc
      (Brook.center Z h),Brook.center_kernel hu]
  rw [physicalPacket,Mica.energy,factor_scale,smul_mulVec,Matrix.mulVec_smul,
    dotProduct_smul,smul_eq_mul,dotProduct_smul,smul_eq_mul,smul_dotProduct,smul_eq_mul]
  have h₀ := read_gram A (Brook.letter (1 : Op Z h)) g (n+1)
  rw [Mica.energy,hc] at h₀
  rw [h₀,← mul_assoc ((√(h:ℝ)*α)^(n+1)),← sq,← pow_mul,
    Nat.mul_comm (n+1) 2,pow_mul _ 2,mul_pow (√(h:ℝ)),sq_sqrt (by positivity),
    mul_pow (2:ℝ),pow_mul α,mul_pow]
  ring

end LogRank.Nimbus
