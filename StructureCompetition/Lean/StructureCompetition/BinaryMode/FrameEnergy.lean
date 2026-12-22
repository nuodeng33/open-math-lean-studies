module

public import StructureCompetition.BinaryMode.FloorComparison

/-! Bessel bounds for an orthonormal family, including a basis of the kernel of a tensor. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E}

theorem bessel_sq (hv : Orthonormal ℝ v) (x : E) : ∑ i, ⟪v i,x⟫^2 ≤ ‖x‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (hv.sum_inner_products_le (s := Finset.univ) x)

theorem bessel_sq_left (hv : Orthonormal ℝ v) (x : E) : ∑ i, ⟪x,v i⟫^2 ≤ ‖x‖^2 := by
  simp_rw [real_inner_comm _ x]
  exact bessel_sq hv x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem energy_rows (A : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ F) :
    energy A=∑ i, ‖row A (b i)‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  rw [energy_basis A e]
  simp_rw [←b.sum_sq_inner_left,←e.sum_sq_inner_right,inner_row]
  exact Finset.sum_comm

theorem energy_frame (A : E →L[ℝ] F) (hv : Orthonormal ℝ v) :
    ∑ i, ‖A (v i)‖^2 ≤ energy A := by
  let b := stdOrthonormalBasis ℝ F
  rw [energy_rows A b]
  simp_rw [←b.sum_sq_inner_left]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [←inner_row]
  exact bessel_sq hv _

theorem energy_unit (A : E →L[ℝ] F) {x : E} (hx : ‖x‖=1) :
    ‖A x‖^2 ≤ energy A := by
  have h : Orthonormal ℝ (fun _ : Fin 1 => x) :=
    ⟨fun _ => hx,fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
  simpa using energy_frame A h

theorem kernel_frame (A : E →L[ℝ] F) :
    ∃ (r : ℕ) (v : Fin r → E), finrank ℝ E ≤ r+finrank ℝ F ∧
      Orthonormal ℝ v ∧ ∀ i, A (v i)=0 := by
  let S := LinearMap.ker A.toLinearMap
  let b := stdOrthonormalBasis ℝ S
  refine ⟨finrank ℝ S,fun i => b i,?_,⟨fun i => b.norm_eq_one i,?_⟩,fun i => (b i).property⟩
  · have h := A.toLinearMap.finrank_range_add_finrank_ker
    have h' := Submodule.finrank_le (LinearMap.range A.toLinearMap)
    unfold S
    omega
  · intro i j ne
    exact b.orthonormal.2 ne

end
end StructureCompetition.BinaryMode
