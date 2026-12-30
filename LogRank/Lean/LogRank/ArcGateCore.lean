module

public import LogRank.ArcGateLinear

/-! The first-order difference has one explicit small factor even on the unchanged component. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

omit [Fintype Z] in
theorem kron_patch (G J : Op Z d) (t : ℝ) :
    kronecker (patch G J t) (patch G J t) =
      t • kronecker J (patch G J t) + (t*(1-t)) • kronecker G J +
      (1-t)^2 • kronecker G G := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [patch,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

def loss (G P : Op Z d) := G*Arc.link Z d - G*Arc.link Z d*kronecker P P

theorem no_loss (hpg : P*G=G) : loss G P * kronecker G G = 0 := by
  rw [loss,Matrix.sub_mul,Matrix.mul_assoc _ (kronecker P P),kron_comp,hpg,sub_self]

theorem core_difference (hpg : P*G=G) (hpj : P*J=P) (t : ℝ) :
    core G J t - core G P t =
      t • (loss G P * kronecker J (patch G J t)) +
      (t*(1-t)) • (loss G P * kronecker G J) := by
  have he : core G J t - core G P t =
      loss G P * kronecker (patch G J t) (patch G J t) := by
    rw [loss,Matrix.sub_mul,Matrix.mul_assoc _ (kronecker P P),kron_comp,patch_left hpg hpj]
    rfl
  rw [he,kron_patch,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,no_loss hpg,smul_zero,add_zero]

theorem two_terms {I : Type} [Fintype I] {t c m : ℝ} {x y : I → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : en x ≤ c*4*m) (hy : en y ≤ c*m) :
    en (t • x + (t*(1-t)) • y) ≤ 10*t^2*c*m := by
  apply (en_add _ _).trans
  rw [en_factor,en_factor,mul_pow]
  have hp := pow_le_one₀ (sub_nonneg.mpr ht') (sub_le_self 1 ht) (n := 2)
  have hq := mul_le_of_le_one_right (sq_nonneg t) hp
  have hk := (mul_le_mul_of_nonneg_right hq (en_nn y)).trans
    (mul_le_mul_of_nonneg_left hy (sq_nonneg t))
  linarith only [hk,mul_le_mul_of_nonneg_left hx (sq_nonneg t)]

end GateProof

end LogRank.Square.Fast.Arc
