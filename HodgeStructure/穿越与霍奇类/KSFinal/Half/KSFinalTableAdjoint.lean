import KSFinalHalf

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem signed_adjoint (i : Axis) :
    (KSFull.E i).transpose = eps i • KSFull.E i := by
  have h : ∀ k x,
      (NineTable.applyAfter chiS (pcol k) x).1 = (ecol k x).1 ∧
      (NineTable.applyAfter chiS (pcol k) x).2 = eps k * (ecol k x).2 := by
    intro j
    fin_cases j <;> decide +kernel
  conv_lhs => rw [KSFull.E,KSFull.dual,mul_neg,Matrix.transpose_neg,
    Matrix.transpose_mul,skewChi,skewP,neg_mul_neg,KSFull.chi,KSFull.P,signedComp]
  rw [eColumn]
  ext a b
  simp only [Matrix.neg_apply,signedMat,Matrix.of_apply,mat,Matrix.smul_apply,
    smul_eq_mul,(h i b).1,(h i b).2]
  split <;> simp

theorem rational_adjoint (i : Axis) :
    (eqAxis i).transpose = (eps i : ℚ) • eqAxis i := by
  rw [eqAxis,← rational_transpose,signed_adjoint,rational_smul]

theorem abs_axis (i : Axis) : |(eps i : ℚ)| = 1 := by
  have he : (eps i : ℚ) * eps i = 1 := by exact_mod_cast epsSq i
  have h := mul_self_eq_one_iff.mp he
  rcases h with h|h <;> simp [h]

theorem rational_orth (i : Axis) :
    (eqAxis i).transpose * eqAxis i = 1 ∧ eqAxis i * (eqAxis i).transpose = 1 := by
  have he : (eps i : ℚ) * eps i = 1 := by exact_mod_cast epsSq i
  rw [rational_adjoint,smul_mul_assoc,mul_smul_comm,qsquare,smul_smul,he,one_smul]
  exact ⟨rfl,rfl⟩

theorem actual_orth (i : Axis) :
    (axes 1 i).transpose * axes 1 i = 1 ∧
    axes 1 i * (axes 1 i).transpose = 1 ∧ |weight 1 i| = 1 := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) i
  · simpa [axes,weight,pos] using rational_orth 0
  · simpa [axes,weight,eV,nuV,companion] using rational_orth 3
  · simpa only [axes,weight,eV,nuV,Fin.cons_succ,Function.comp_apply]
      using And.intro (rational_orth (keep l)).1
        (And.intro (rational_orth (keep l)).2 (abs_axis (keep l)))

theorem chi_orthogonal : (χ⁻¹).val = χ.val.transpose := by
  rw [skew]
  change rational (-KSFull.chi) = -rational KSFull.chi
  rw [map_neg]

theorem actual_adapted :
    (system one_ne_zero).Adapted (adjoint χ skew) (Energy.frobenius ℚ KSFull.C) := by
  constructor
  · intro i x y
    have h : ((system one_ne_zero).E i).transpose * (system one_ne_zero).E i = 1 := by
      change (axes 1 i).transpose.transpose * (axes 1 i).transpose = _
      rw [Matrix.transpose_transpose,(actual_orth i).2.1]
    rw [show |(system one_ne_zero).ν i| = 1 from (actual_orth i).2.2]
    exact Energy.frobenius_left _ h x y
  · intro i x y
    have h : (system one_ne_zero).E i * ((system one_ne_zero).E i).transpose = 1 := by
      change (axes 1 i).transpose * (axes 1 i).transpose.transpose = _
      rw [Matrix.transpose_transpose,(actual_orth i).1]
    rw [show |(system one_ne_zero).ν i| = 1 from (actual_orth i).2.2]
    exact Energy.frobenius_right _ h x y
  · intro x y
    exact (Energy.frobenius_adj χ skew chi_orthogonal x y).trans (one_mul _)

end Actual

end
end KSFinal
