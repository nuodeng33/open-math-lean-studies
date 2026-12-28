import ChamberFiveZeros
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
def coords (x : Raw45) : Raw45 :=
  fun k => if k.val < 43 then (rawData x).Y.coeff k.val else if k.val = 43 then x 0 else x 1

theorem coords_analytic : AnalyticAt ℝ coords baseR := by
  apply analyticAt_pi_iff.mpr
  intro k
  by_cases h : k.val < 43
  · simpa [coords,h] using output_analytic k.val
  · by_cases h' : k.val = 43
    · simp [coords,h']
      apply ContDiffAt.analyticAt
      fun_prop
    · simp only [coords,h,h',ite_false]
      apply ContDiffAt.analyticAt
      fun_prop

theorem pivot_last (b : Fin 45) :
    Perturbed.Tab.P 43 b = basisVec b 0 ∧ Perturbed.Tab.P 44 b = basisVec b 1 := by
  have h : ∀ k : Fin 45,
      Perturbed.Tab.rationalPivot 43 k = (if k=0 then 1 else 0) ∧
      Perturbed.Tab.rationalPivot 44 k = (if k=1 then 1 else 0) := by decide +kernel
  obtain ⟨h1,h2⟩ := h b
  constructor
  · change ((Perturbed.Tab.rationalPivot 43 b:ℚ):ℝ) = _
    rw [h1]
    by_cases hb : b=0 <;> simp [basisVec,hb,eq_comm]
  · change ((Perturbed.Tab.rationalPivot 44 b:ℚ):ℝ) = _
    rw [h2]
    by_cases hb : b=1 <;> simp [basisVec,hb,eq_comm]

theorem coords_direction (k b : Fin 45) :
    HasDerivAt (fun s : ℝ => coords (fun i => baseR i+s*basisVec b i) k) (Perturbed.Tab.P k b) 0 := by
  by_cases h : k.val < 43
  · simp only [coords,h,ite_true,output_eq]
    simpa only [output_real_entry ⟨k.val,h⟩ b] using (eYout k.val).hasDerivAt_real baseR (basisVec b)
  · by_cases h' : k.val = 43
    · have eq : k = 43 := Fin.ext h'
      subst k
      norm_num [coords]
      rw [(pivot_last b).1]
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (basisVec b 0)).const_add (baseR 0)
    · have eq : k = 44 := Fin.ext (by omega)
      subst k
      norm_num [coords]
      rw [(pivot_last b).2]
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (basisVec b 1)).const_add (baseR 1)

theorem coords_deriv_entry (k b : Fin 45) :
    fderiv ℝ coords baseR (basisVec b) k = Perturbed.Tab.P k b := by
  have hp : HasDerivAt (fun s : ℝ => baseR + s • basisVec b) (basisVec b) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (basisVec b)).const_add baseR)
  have hd : HasFDerivAt coords (fderiv ℝ coords baseR) (baseR + (0:ℝ) • basisVec b) := by
    simpa only [zero_smul,add_zero] using coords_analytic.differentiableAt.hasFDerivAt
  have he := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hp)
  exact he.unique (coords_direction k b)

theorem coords_deriv_injective :
    Function.Injective (fderiv ℝ coords baseR) := by
  have eq (w : Raw45) : fderiv ℝ coords baseR w = Perturbed.Tab.P *ᵥ w := by
    have expan : w=∑ b : Fin 45, w b • basisVec b := by
      funext k
      simp [Finset.sum_apply,basisVec]
    conv_lhs => rw [expan,map_sum]
    funext k
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coords_deriv_entry]
    change (∑ b : Fin 45, w b * Perturbed.Tab.P k b) = ∑ b : Fin 45, Perturbed.Tab.P k b * w b
    exact Finset.sum_congr rfl (fun b _ => mul_comm (w b) _)
  intro x y he
  exact Matrix.mulVec_injective_of_det_ne_zero Perturbed.Tab.detP ((eq x).symm.trans (he.trans (eq y)))

theorem coords_local_inverse : ∃ g : Raw45 → Raw45,
    g (coords baseR) = baseR ∧
    (∀ᶠ y in 𝓝 (coords baseR), AnalyticAt ℝ g y ∧ coords (g y)=y) ∧
    (∀ᶠ x in 𝓝 baseR, g (coords x)=x) := by
  let L := fderiv ℝ coords baseR
  have hi : Function.Injective L.toLinearMap := coords_deriv_injective
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : Module.finrank ℝ Raw45 = Module.finrank ℝ Raw45)).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  have he : fderiv ℝ coords baseR = (e : Raw45 →L[ℝ] Raw45) := rfl
  have hf := coords_analytic.hasStrictFDerivAt
  rw [he] at hf
  let H := hf.toOpenPartialHomeomorph coords
  have hg : AnalyticAt ℝ H.symm (coords baseR) :=
    H.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source coords_analytic he
  exact ⟨H.symm,hf.localInverse_apply_image,
    hg.eventually_analyticAt.and hf.eventually_right_inverse,hf.eventually_left_inverse⟩

#print axioms coords_local_inverse
end
end Chapter10.WeakJacobian.Paper.Pert
