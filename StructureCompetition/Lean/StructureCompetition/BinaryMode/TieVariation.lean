module

public import StructureCompetition.BinaryMode.Ties
public import StructureCompetition.BinaryMode.Supported

/-! Quadratic rigidity on every nearby rotation in a pair of tied rows. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mixed_diagonal (B : E →L[ℝ] E) (x y : E) (t : ℝ) :
    (1+t^2)*⟪mix x y t,B (mix x y t)⟫ =
      ⟪x,B x⟫ + t*(⟪x,B y⟫+⟪y,B x⟫) + t^2*⟪y,B y⟫ := by
  unfold mix
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,←mul_assoc _ _ ⟪x+t • y,_⟫,
    ← sq,inv_pow,Real.sq_sqrt (by positivity),←mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul,map_add,map_smul,inner_add_left,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem tie_quadratic (B : E →L[ℝ] E) (x y : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪mix x y t,B (mix x y t)⟫=⟪x,B x⟫) :
    ⟪x,B x⟫=⟪y,B y⟫ ∧ ⟪x,B y⟫+⟪y,B x⟫=0 := by
  let a := ⟪x,B y⟫+⟪y,B x⟫
  let b := ⟪y,B y⟫-⟪x,B x⟫
  have eq : ∀ᶠ t : ℝ in 𝓝 0, t*a+t^2*b=0 := by
    filter_upwards [h] with t ht
    have e := mixed_diagonal B x y t
    rw [ht] at e
    unfold a b
    linarith only [e]
  have p := local_slope (eq.mono (fun _ he => he.le))
  have q : ∀ᶠ t : ℝ in 𝓝 0, t*(-a)+t^2*(-b)≤0 := by
    filter_upwards [eq] with t ht
    linarith only [ht]
  exact ⟨(sub_eq_zero.mp (le_antisymm p.2 (neg_nonpos.mp (local_slope q).2))).symm,p.1⟩

end General

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}
  {B : Domain n →L[ℝ] Domain n}

private theorem comp_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ℝ → E →L[ℝ] F} {R : ℝ → E →L[ℝ] E}
    (hp : DifferentiableAt ℝ P 0) (hr : DifferentiableAt ℝ R 0) (c : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => (P t).comp (R (c*t))) 0 := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => c*t) 0 := by fun_prop
  have hh := (show DifferentiableAt ℝ R (c*0) from by rwa [mul_zero]).comp 0 hc
  exact hp.clm_comp hh

theorem all_tied (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    (hb : Supported T D B) {u : Vec m} {v : Vec k} (hu : Tied T u) (hv : Tied D v) :
    ⟪row T u,B (row T u)⟫=⟪row D v,B (row D v)⟫ ∧
    ⟪row T u,B (row D v)⟫+⟪row D v,B (row T u)⟫=0 := by
  have hc : Controls T D T := fun z => le_add_of_nonneg_right (sq_nonneg _)
  have hz := silent_maximum hn hw hc (supported_silent hb) h
  obtain ⟨R,hr,hd,hR⟩ := supported_deformation hn hw hb
  let P := swapPath T D u v
  let x := row T u
  let y := row D v
  let a := ⟪x,B y⟫+⟪y,B x⟫
  let b := ⟪y,B y⟫-⟪x,B x⟫
  have eq (t) : moment (P t) B=(t*a+t^2*b)/(1+t^2) := by
    unfold P swapPath
    rw [moment_replace T hu.1,hz,eq_div_iff (by positivity)]
    unfold a b x y
    linarith only [mixed_diagonal B (row T u) (row D v) t]
  let A := fun c t : ℝ => (P t).comp (R (c*t))
  have h0 (c) : A c 0=T := by
    unfold A P
    rw [mul_zero,hr,swap_zero]
    rfl
  have dh (c) : DifferentiableAt ℝ (A c) 0 :=
    comp_curve (P := P) (R := R) (swap_diff T D u v) hd c
  have feas (c) : ∀ᶠ t in 𝓝 (0:ℝ), Feasible (A c t) ∧
      energy (A c t) - energy T = t^2*(c*(a+t*b)/(1+t^2)) := by
    have ht : Tendsto (fun t : ℝ => c*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => c*t) by fun_prop).tendsto 0
    filter_upwards [ht.eventually hR] with t ht'
    obtain ⟨hf,he⟩ := ht' (P t) (swap_controlled T D hu.1 hv.1 t)
    refine ⟨hf,?_⟩
    unfold A
    rw [he,eq,show energy (P t)=energy T from
      swap_tie hn hw h hu.1 hv.1 (hv.2.trans hu.2.symm) t]
    ring
  have bound (c : ℝ) : c*a ≤ 0 := by
    have cd : ContinuousAt (fun t : ℝ => c*(a+t*b)/(1+t^2)) 0 :=
      by fun_prop (disch := norm_num)
    have he := third_lower h (h0 c) (dh c) ((feas c).mono fun _ he => he.1)
      (by decide : (2:ℕ)≤3) cd ((feas c).mono fun _ he => he.2.symm)
    simpa using he
  have ha : a=0 := by linarith only [bound 1,bound (-1)]
  have hc' : ContinuousAt (fun t : ℝ => b/(1+t^2)) 0 := by fun_prop (disch := norm_num)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), t^3*(b/(1+t^2))=energy (A 1 t)-energy T := by
    filter_upwards [feas 1] with t ht
    rw [ht.2,ha]
    ring
  have h3 := third_odd h (h0 1) (dh 1) ((feas 1).mono fun _ hh => hh.1)
    (le_refl 3) (by decide) hc' he
  have hb' : b=0 := by simpa using h3
  exact ⟨(sub_eq_zero.mp hb').symm,ha⟩

end
end StructureCompetition.BinaryMode
