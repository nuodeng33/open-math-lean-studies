import MAISO4MatrixStress

/-! # A zero off-diagonal entry forces both ordered residual moments to vanish -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



theorem split_integrable (hS : 0 ≤ S) (hu : S ≤ 1)
    (j : Fin (m+1)) {f : X (m+1) → ℝ} (hf : Integrable f (inputLaw (m+1) S)) :
    (∫ x, f x ∂inputLaw (m+1) S) =
      ∫ y, ∫ t, f (Fin.insertNth j t y) ∂coordinateLaw S ∂inputLaw m S := by
  letI := coordinateLaw_probability hS hu
  letI := inputLaw_probability m hS hu
  let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) j).symm
  have hp : MeasurePreserving eqv ((coordinateLaw S).prod (inputLaw m S))
      (inputLaw (m+1) S) :=
    (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw S) j).symm _
  have hi : Integrable (fun z => f (eqv z)) ((coordinateLaw S).prod (inputLaw m S)) :=
    (hp.integrable_comp_emb eqv.measurableEmbedding).2 hf
  exact (hp.integral_comp' f).symm.trans (integral_prod_symm _ hi)

theorem uncorrelated (hS : 0 ≤ S) (hu : S ≤ 1)
    {j : Fin m} {f : X m → ℝ} (hf : Integrable f (inputLaw m S))
    (hg : Integrable (fun x => f x * x j) (inputLaw m S))
    (h : ∀ x t, f (Function.update x j t) = f x) :
    (∫ x, f x * x j ∂inputLaw m S) =
      (∫ x, f x ∂inputLaw m S) * (∫ t, t ∂coordinateLaw S) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    letI := coordinateLaw_probability hS hu
    rw [split_integrable hS hu j hg,split_integrable hS hu j hf, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have he (t : ℝ) : f (Fin.insertNth j t y) = f (Fin.insertNth j 0 y) := by
      simpa using h (Fin.insertNth j 0 y) t
    simp only [he,Fin.insertNth_apply_same,integral_const]
    simp
    exact integral_const_mul _ (fun t : ℝ => t)

theorem stress_zero {W : Net n m} {b : X m} {i j : Fin m}
    (hS : 0 ≤ S) (hu : S ≤ 1) (h : optimum S 1 W b) (hij : i ≠ j)
    (hg : (W.transpose * W) i j = 0) : stress S W b i j = 0 := by
  have hf (x : X m) (t : ℝ) : residue W b i (Function.update x j t) = residue W b i x := by
    unfold residue score
    rw [Function.update_of_ne hij,freeze_affine,
      split_affine ((W.transpose * W) i) (b i) x j,hg,zero_mul,zero_mul]
  exact (uncorrelated hS hu (residue_integrable hS hu W b i)
    (residue_times hS hu W b i (continuous_apply j)) hf).trans
    (by rw [bias_stationary hS hu h i, zero_mul])

#print axioms stress_zero

end
end MAIS.O4.Rank
