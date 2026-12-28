module
public import Ch6Upper.Plane56Readout
public import Ch6Upper.Plane56Analytic

@[expose] public section

/-! A uniform derivative estimate for the restrictions of the inverse chart
    to the 49 higher coordinates. -/
namespace Ch6Upper.Plane56
open Matrix Filter Set Topology Ch6Upper.BoxInverse JetWords.LowPlane
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

def pad : Block →ₗ[ℝ] VecN 55 where
  toFun x i := if h : 6 ≤ i.val then x ⟨54-i.val,by omega⟩ else 0
  map_add' := by
    intro x y
    ext i
    by_cases h : 6 ≤ i.val <;> simp [h]
  map_smul' := by
    intro c x
    ext i
    by_cases h : 6 ≤ i.val <;> simp [h]

theorem pad_le (x : Block) : ‖pad x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  by_cases h : 6 ≤ i.val
  · simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
    exact norm_le_pi_norm _ _
  · simp [pad,h]

def padL : Block →L[ℝ] VecN 55 :=
  pad.mkContinuous 1 (fun x => by rw [one_mul]; exact pad_le x)

theorem target_eq (x : Block) : target x = padL x + center := by
  ext i
  change target x i = pad x i + target 0 i
  by_cases h : 6 ≤ i.val <;> simp [target,pad,h]

theorem target_close (x : Block) (hx : ∀ i, |x i| ≤ radius) (i : Fin 55) :
    |target x i - center i| ≤ radius := by
  rw [target_eq, Pi.add_apply,add_sub_cancel_right]
  have norm : ‖x‖ ≤ radius := by
    rw [pi_norm_le_iff_of_nonneg (by unfold radius; positivity : 0 ≤ radius)]
    exact hx
  exact (norm_le_pi_norm (pad x) i).trans ((pad_le x).trans norm)

def inverseBound (z : VecN 55) : Prop :=
  ∀ v : VecN 55, ‖v‖ ≤ 2^15 * ‖fderiv ℝ chart z v‖

theorem inverse_bound_of_rows {z : VecN 55} {P : Matrix (Fin 55) (Fin 55) ℝ}
    (hnorm : ∀ i : Fin 55, ∑ j, |P i j| ≤ 128)
    (hdef : ∀ i : Fin 55, ∑ k : Fin 55, |(if i = k then (1 : ℝ) else 0) -
       ∑ j : Fin 55, P i j * (fderiv ℝ chart z (Pi.single k 1)) j| ≤ 1 / 16) :
    inverseBound z := by
  let A := clmOfMatrix P
  let L := fderiv ℝ chart z
  have ha : ‖A‖ ≤ 128 := by
    refine opNorm_le_of_row_sum_le A (by norm_num) ?_
    intro i
    simpa [A,clmOfMatrix_apply,Pi.single_apply] using hnorm i
  have hd : ‖ContinuousLinearMap.id ℝ (VecN 55) - A.comp L‖ ≤ 1/16 := by
    refine opNorm_le_of_row_sum_le _ (by norm_num) ?_
    intro i
    change ∑ k : Fin 55, |(Pi.single k 1 : VecN 55) i -
      clmOfMatrix P (L (Pi.single k 1)) i| ≤ 1/16
    simpa only [L,clmOfMatrix_apply,Pi.single_apply,eq_comm] using hdef i
  intro v
  change ‖v‖ ≤ _ * ‖L v‖
  have hu := one_sub_defect_norm_le hd v
  have hl := (A.le_opNorm (L v)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  linarith [norm_nonneg (L v)]

structure InverseData (ψ : VecN 55 → VecN 55) (δ : ℝ) : Prop where
  margin : radius < δ
  solves : ∀ w : VecN 55, (∀ i, |w i - center i| < δ) →
    chart (ψ w) = w ∧ AnalyticAt ℝ ψ w ∧ inverseBound (ψ w)

theorem inverse_control {ψ : VecN 55 → VecN 55} {δ : ℝ}
    (hi : InverseData ψ δ) (i : Fin 55) :
    Controlled (fun x => ψ (target x) i) := by
  intro x hx
  have ht : HasFDerivAt target padL x := by
    rw [show target = (fun y => padL y + center) from funext target_eq]
    exact padL.hasFDerivAt.add_const _
  have hy : ∀ j, |target x j - center j| < δ :=
    fun j => (target_close x hx j).trans_lt hi.margin
  obtain ⟨_,han,lower⟩ := hi.solves _ hy
  let s := ψ ∘ target
  have ds : DifferentiableAt ℝ s x := han.differentiableAt.comp x ht.differentiableAt
  have hlo : ∀ᶠ y in 𝓝 x, ∀ j, |target y j - center j| < δ := by
    refine Filter.eventually_all.mpr (fun j => ?_)
    have c : ContinuousAt (fun y => |target y j - center j|) x :=
      (((continuous_apply j).continuousAt.comp ht.continuousAt).sub continuousAt_const).abs
    exact c.eventually (gt_mem_nhds (hy j))
  have eq : target =ᶠ[𝓝 x] (chart ∘ s) := by
    filter_upwards [hlo] with y h
    exact (hi.solves _ h).1.symm
  have hc := (chart_analytic (s x)).differentiableAt.hasFDerivAt.comp x ds.hasFDerivAt
  have he := (hc.congr_of_eventuallyEq eq).unique ht
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 55 => ℝ) i
  refine ⟨π.comp (fderiv ℝ s x),π.hasFDerivAt.comp x ds.hasFDerivAt,?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro v
  have inequality := lower (fderiv ℝ s x v)
  change ‖fderiv ℝ s x v‖ ≤ 2^15 * ‖((fderiv ℝ chart (s x)).comp (fderiv ℝ s x)) v‖ at inequality
  rw [he] at inequality
  exact (norm_le_pi_norm (fderiv ℝ s x v) i).trans
    (inequality.trans (mul_le_mul_of_nonneg_left (pad_le v) (by positivity)))

#print axioms inverse_bound_of_rows
#print axioms inverse_control

end
end Ch6Upper.Plane56
