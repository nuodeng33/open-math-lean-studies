module

public import StructureCompetition.BinaryMode.Diagonal

/-! Testing all three factors on the three single-coordinate deviations. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

def leaning (i j : Fin 2) (x : ℝ) := standard 2 i + x • standard 2 j

theorem leaning_sq {i j : Fin 2} (ne : i≠j) (x : ℝ) :
    ‖leaning i j x‖ ^ 2 = 1+x^2 := by
  rw [leaning,norm_add_sq_real,real_inner_smul_right,standard_inner,ite_eq_right ne,
    norm_smul,Real.norm_eq_abs]
  simp [sq_abs]

theorem cube_probe (T : Tensor 2 2) (i j : Fin 2) (x y z : ℝ) :
    ⟪leaning i j x,T (leaning i j y ⊗ₜ[ℝ] leaning i j z)⟫ =
      entry T i i i + x*entry T j i i + y*entry T i j i + z*entry T i i j
        + x*y*entry T j j i + x*z*entry T j i j + y*z*entry T i j j + x*y*z*entry T j j j := by
  simp only [leaning,entry,add_tmul,tmul_add,←smul_tmul',tmul_smul,map_add,map_smul,
    inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right]
  ring

theorem cube_probe_bound (T : Tensor 2 2) (a b c : Vec 2) :
    ⟪a,T (b ⊗ₜ[ℝ] c)⟫ ≤ spectral T * (‖a‖*‖b‖*‖c‖) := by
  calc
    _ ≤ ‖a‖ * ‖T (b ⊗ₜ[ℝ] c)‖ := real_inner_le_norm _ _
    _ ≤ ‖a‖ * (‖b‖*‖c‖*spectral T) := by
      exact mul_le_mul_of_nonneg_left (norm_on_product T b c) (norm_nonneg a)
    _ = _ := by ring

private theorem leaning_pairs {x y δ : ℝ} (hd : 0≤δ) (h : δ≤1)
    (hx : |x|≤δ) (hy : |y|≤δ) : x^2*y^2 ≤ δ^3 := by
  have hx' : x^2≤δ^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hy' : y^2≤δ^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  calc
    _ ≤ δ^2*δ^2 := by gcongr
    _ = δ^4 := by ring
    _ ≤ _ := pow_le_pow_of_le_one hd h (by decide)

theorem leaning_product {i j : Fin 2} (ne : i≠j) {x y z δ : ℝ}
    (hd : 0≤δ) (h : δ≤1) (hx : |x|≤δ) (hy : |y|≤δ) (hz : |z|≤δ) :
    ‖leaning i j x‖ * ‖leaning i j y‖ * ‖leaning i j z‖ ≤ 1+(x^2+y^2+z^2)/2 + 2*δ^3 := by
  let a := ‖leaning i j x‖ * ‖leaning i j y‖ * ‖leaning i j z‖
  have e : a^2=(1+x^2)*(1+y^2)*(1+z^2) := by
    unfold a
    rw [mul_pow,mul_pow,leaning_sq ne,leaning_sq ne,leaning_sq ne]
  have hxy := leaning_pairs hd h hx hy
  have hz' : z^2≤1 := by simpa using sq_le_sq.mpr ((hz.trans h).trans (le_abs_self _))
  have ht : x^2*y^2*z^2≤δ^3 := (mul_le_of_le_one_right (by positivity) hz').trans hxy
  change a ≤ _
  linarith only [e,sq_nonneg (a-1),hxy,leaning_pairs hd h hx hz,leaning_pairs hd h hy hz,ht]

end
end StructureCompetition.BinaryMode
