module

public import LogRank.BlendNorm
public import LogRank.RamseyCount

/-! An ordered sampling identity for rectangular matrix products. Repeated indices require no separate convention. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype I] [DecidableEq I]

theorem expand (L : Matrix I X ℝ) (R : Matrix X I ℝ) :
    (L*R).det = ∑ x : I → X, (L.submatrix id x).det * ∏ i, R (x i) i := by
  simp only [det_apply',Matrix.mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ,
    Finset.sum_mul,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_comm]
  simp only [prod_mul_distrib,mul_assoc]

theorem binet (L : Matrix I X ℝ) (R : Matrix X I ℝ) :
    (Fintype.card I).factorial * (L*R).det =
      ∑ x : I → X, (L.submatrix id x).det * (R.submatrix x id).det := by
  classical
  have hx (x : I → X) : (R.submatrix x id).det =
      ∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ:ℤ) * ∏ i, R (x (σ i)) i := by
    rw [det_apply'];rfl
  simp_rw [hx,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Equiv.Perm I, (L*R).det := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm]
    _ = _ := by
      refine sum_congr rfl (fun σ _ => ?_)
      rw [expand]
      symm
      refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl X)) _ _ (fun x => ?_)
      change (L.submatrix id x).det * ((Equiv.Perm.sign σ:ℤ) * ∏ i, R (x (σ i)) i) =
        ((L.submatrix id x).submatrix id σ).det * ∏ i, R (x (σ i)) i
      rw [det_permute']
      ring

end LogRank.Volume
