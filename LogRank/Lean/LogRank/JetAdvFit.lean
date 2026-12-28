module

public import LogRank.JetAdvProbe

/-! Projection, reshaping, and the exact adjoint identity needed for crossed contraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X I L : Type} [Fintype Z] (z : X → Z → ℝ) (x : X)

def advSample (P : Matrix (Key Z d) I ℝ) :
    Matrix (Key Z d) (Key Z d × I) ℝ :=
  ((2:ℝ)^d)⁻¹ • (F z x * spun (spread P))

theorem adv_kron_read (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ)
    (a : Key Z d) (b : L) (i : I) :
    (kronecker (F z x) C *ᵥ cut Z d *ᵥ P.col i) (a,b) =
    (F (d := d) z x * spun (C * spread P)) a (b,i) := by
  change (∑ t : Key Z d × Key Z d, F z x a t.1 * C b t.2 * (cut Z d * P) t i) = _
  rw [Fintype.sum_prod_type,Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [spun_apply]
  conv_rhs => rw [Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable [Fintype I]

theorem adv_sample_mass (P : Matrix (Key Z d) I ℝ) :
    Angle.mass (advSample z x P) ≤ Angle.mass P := by
  rw [advSample,adv_mass_smul]
  apply adv_normalize
  exact (adv_mass_left (F_contractive _ _) _).trans
    ((spun_mass _).trans_le (spread_mass _))

theorem adv_spun_stack (C : Matrix L (Key Z d) ℝ) (M : Matrix (Key Z d) (Key Z d × I) ℝ) :
    spun M * (stack C I)ᵀ = spun (C * M) := by
  classical
  ext a ⟨b,i⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,stack,transpose_apply,
    Matrix.of_apply,mul_ite,mul_zero,spun_apply]
  simp [mul_comm]

theorem adv_sample_stack (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ) :
    advSample z x P * (stack C I)ᵀ =
    ((2:ℝ)^d)⁻¹ • (F z x * spun (C * spread P)) := by
  rw [advSample,Matrix.smul_mul,Matrix.mul_assoc,adv_spun_stack]

theorem adv_fit (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ)
    (he : E (d := d) z x * P = 0) :
    flat (advSample z x P * (stack C I)ᵀ) =
    (advBlock (advBase z x C) I)ᵀ *ᵥ flat P := by
  funext ⟨a,b,i⟩
  have hv : E z x *ᵥ P.col i = 0 := by
    change (E (d := d) z x * P).col i = 0
    rw [he]
    rfl
  rw [adv_sample_stack,adv_block_trans,adv_base_trans z x _ _ hv,Pi.smul_apply,
    adv_kron_read]
  rfl

end LogRank.Jet
