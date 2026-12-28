module

public import StructureCompetition.BinaryMode.Compress

/-! Dropping an orthogonal family and enlarging another before compressing back to the prescribed row space. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {h : ι → E} {l : κ → E} {p c : ι → ℝ} {q : κ → ℝ}

omit [FiniteDimensional ℝ E] in
theorem adjust_perp (c : κ → ℝ) (x z : E) (ho : ∀ j, ⟪x,l j⟫=0) :
    ⟪x,adjust l c z⟫=⟪x,z⟫ := by
  simp [adjust_apply,inner_add_right,inner_sum,real_inner_smul_right,ho]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem split_rescaling_sq {A : E →L[ℝ] F}
    (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l) (ho : ∀ i j, ⟪h i,l j⟫=0)
    (hp : ∀ i y, ⟪A (h i),A y⟫=p i*⟪h i,y⟫)
    (hq : ∀ i y, ⟪A (l i),A y⟫=q i*⟪l i,y⟫) (c : ι → ℝ) (x : E) :
    ‖A (adjust h c (adjust l (fun _ => 0) x))‖^2 =
      ‖A x‖^2 - ∑ j, q j*⟪l j,x⟫^2 + ∑ i, ((c i)^2-1)*p i*⟪h i,x⟫^2 := by
  rw [adjust_image_sq hh hp,adjust_image_sq hl hq]
  simp only [adjust_perp _ _ _ (ho _),zero_pow (by decide : (2:ℕ)≠0),zero_sub,neg_mul,
    one_mul,Finset.sum_neg_distrib]
  rw [←sub_eq_add_neg]

theorem retain_overlap (T : E →L[ℝ] F) (ho : ∀ i j, ⟪h i,l j⟫=0) (hc : ∀ i, 1≤c i) :
    energy T - ∑ j, ‖T (l j)‖^2 ≤
      overlap T ((T.comp (adjust h c)).comp (adjust l (fun _ => 0))) := by
  have he (j) : (T.comp (adjust h c)) (l j)=T (l j) := by
    rw [ContinuousLinearMap.comp_apply,adjust_fixed _ (fun i => ho i j)]
  rw [overlap_adjust,overlap_adjust]
  have hp : 0≤∑ i, (c i-1)*⟪T (h i),T (h i)⟫ := by
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hc i))
      real_inner_self_nonneg)
  simp only [he,zero_sub,neg_mul,one_mul,real_inner_self_eq_norm_sq,Finset.sum_neg_distrib] at *
  change energy T - _ ≤ energy T + _ + _
  linarith only [hp]

theorem retain (T : E →L[ℝ] F) (D : E →L[ℝ] G)
    (hh : Orthonormal ℝ h) (hl : Orthonormal ℝ l) (ho : ∀ i j, ⟪h i,l j⟫=0)
    (hp : ∀ i y, ⟪joint T D (h i),joint T D y⟫=p i*⟪h i,y⟫)
    (hq : ∀ i y, ⟪joint T D (l i),joint T D y⟫=q i*⟪l i,y⟫)
    (hc : ∀ i, 1≤c i) (hd : finrank ℝ E ≤ Fintype.card κ + finrank ℝ F) :
    ∃ U : E →L[ℝ] F,
      (∀ x, ‖U x‖^2 = ‖joint T D x‖^2 - ∑ j, q j*⟪l j,x⟫^2 +
        ∑ i, ((c i)^2-1)*p i*⟪h i,x⟫^2) ∧
      energy (T-U) ≤ energy U - energy T + 2*∑ j, ‖T (l j)‖^2 := by
  let R := (adjust h c).comp (adjust l (fun _ => 0))
  have hz (i) : R (l i) = 0 := by
    unfold R
    rw [ContinuousLinearMap.comp_apply,adjust_at hl,zero_smul,map_zero]
  obtain ⟨U,hu,he⟩ := compress T D R hl hz hd
  refine ⟨U,fun x => (hu x).trans (split_rescaling_sq hh hl ho hp hq c x),?_⟩
  have hv := (retain_overlap T ho hc).trans he
  rw [energy_sub]
  linarith only [hv]

end
end StructureCompetition.BinaryMode
