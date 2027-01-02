module

public import LogRank.AdjoinRead
public import LogRank.FlintFilter

/-! Two independent contractions use only the first right factor in the Hankel approximation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Adjoin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d h K s : ℕ} {g u : Coef Z h} {P : Op Z h}
    {F B : Matrix (Key Z h) I ℝ} {G : Matrix (Key Z h) J ℝ}
    {ρ ε δ α η r M N : ℝ}

def pairPrice (K d h s : ℕ) (ρ ε δ r M N η : ℝ) :=
  4^s * Fold.screenCost K d h s ρ ε δ (4^h * r)
    (((4:ℝ)^h)^2 * M) N (r^2 * Flint.prior h + N) (ε^2 * (4^h * r)^2 + η^2)

private theorem down_contract {H : Matrix (Key Z h) I ℝ} (hc : Contractive H) :
    Contractive (down Z h * H) := by
  intro v
  rw [test,← mulVec_mulVec]
  exact (down_short _).trans (hc v)

theorem pair (ht : Jade.Target P ε u) (ho : Fold.Screen K d s ρ ε δ α g u P)
    (hf : Contractive F) (hg : Contractive G) (he : F = kernel u * B)
    (hb : Cost B (r^2)) (hm : Angle.mass B ≤ M)
    (hz : ∀ i, G (Jet.empty Z h) i = 0) (hn : Angle.mass G ≤ N)
    (hv : Cost (down Z h * G - P * (down Z h * G)) (η^2)) :
    α^(2*s) * en (read (fromCols (down Z h * F) (down Z h * G)) (concat g g) s) ≤
      pairPrice K d h s ρ ε δ r M N η := by
  have hs : down Z h * F = hankel u * (up Z h * B) := by
    rw [he,← Matrix.mul_assoc,Fold.down_kernel,Matrix.mul_assoc]
  have hB : Cost (up Z h * B) ((4^h*r)^2) := by
    rw [mul_pow]
    exact up_cost.comp hb (sq_nonneg _)
  have hM := (up_cost.frobenius B).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hF : Angle.mass F ≤ r^2 * Flint.prior h := by
    rw [he]
    exact (hb.right_mul (sq_nonneg _) _).trans
      (mul_le_mul_of_nonneg_left (Flint.prior_le ht.small) (sq_nonneg _))
  refine pair_screen ho (down_contract hf) (down_contract hg) ?_ hs hB hM
    ((adv_mass_left down_short F).trans hF) ((adv_mass_left down_short G).trans hn)
    (by positivity) ?_ (sq_nonneg _) hv
  · intro i
    rw [down,diagonal_mul,hz,mul_zero]
  rw [hs,← Matrix.mul_assoc P,← Matrix.sub_mul]
  exact ht.close.comp hB (sq_nonneg _)

end LogRank.Adjoin
