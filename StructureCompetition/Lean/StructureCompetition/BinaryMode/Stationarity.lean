module

public import StructureCompetition.BinaryMode.ThirdOrder
public import StructureCompetition.BinaryMode.Mix

/-! Stationarity under all row exchanges, including equality of the two row lengths. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

def Whole (T : Tensor m n) (D : Tensor k n) : Prop :=
  ∀ x y, ‖T (x ⊗ₜ[ℝ] y)‖^2 + ‖D (x ⊗ₜ[ℝ] y)‖^2 = ‖x‖^2*‖y‖^2

def Controls (T : Tensor m n) (D : Tensor k n) (U : Tensor m n) : Prop :=
  ∀ z, ‖U z‖^2 ≤ ‖T z‖^2+‖D z‖^2

theorem controlled_feasible (hn : 0<n) (hw : Whole T D) {U : Tensor m n}
    (hc : Controls T D U) : Feasible U := by
  apply (spectral_le_iff hn _ _).mpr
  intro x hx y hy
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact (hc (x ⊗ₜ[ℝ] y)).trans_eq (by rw [hw,hx,hy,one_pow,mul_one])

theorem whole_energy (hw : Whole T D) : energy T + energy D = 2*(n:ℝ) := by
  rw [energy_products T (standard 2) (standard n),energy_products D (standard 2) (standard n),
    ←Finset.sum_add_distrib]
  unfold Whole at hw
  simp only [hw,OrthonormalBasis.norm_eq_one,one_pow,mul_one]
  simp

def swapPath (T : Tensor m n) (D : Tensor k n) (u : Vec m) (v : Vec k) (t : ℝ) :=
  replaceRow T u (mix (row T u) (row D v) t)

theorem swap_continuous (T : Tensor m n) (D : Tensor k n) (u : Vec m) (v : Vec k) :
    Continuous (swapPath T D u v) :=
  (continuous_replace T u).comp (mix_continuous _ _)

theorem swap_zero (T : Tensor m n) (D : Tensor k n) (u : Vec m) (v : Vec k) :
    swapPath T D u v 0=T := by rw [swapPath,mix_zero,replace_self]

theorem swap_controlled (T : Tensor m n) (D : Tensor k n) {u : Vec m} {v : Vec k}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (t : ℝ) : Controls T D (swapPath T D u v t) := by
  intro z
  rw [swapPath,replace_sq T hu]
  have hl := mix_pair_bound (row T u) (row D v) z t
  have hz : ⟪row D v,z⟫^2≤‖D z‖^2 := by
    have he := norm_inner_le_norm (𝕜 := ℝ) v (D z)
    rw [hv,one_mul] at he
    have ht := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [Real.norm_eq_abs,sq_abs] at ht
    exact (congrArg (fun a : ℝ => a^2) (row_inner D v z)).trans_le ht
  linarith only [hl,hz]

theorem swap_diff (T : Tensor m n) (D : Tensor k n) (u : Vec m) (v : Vec k) :
    DifferentiableAt ℝ (swapPath T D u v) 0 := by
  let P := (StrongDual.smulRightL ℝ (Domain n) (Vec m)).flip u
  change DifferentiableAt ℝ (fun t : ℝ => T + P
    (innerSL ℝ (mix (row T u) (row D v) t - row T u))) 0
  apply DifferentiableAt.add (differentiableAt_const _)
  let W : Domain n →L[ℝ] StrongDual ℝ (Domain n) := innerSL ℝ
  have hmix : DifferentiableAt ℝ (fun t => mix (row T u) (row D v) t-row T u) 0 := by
    unfold mix
    fun_prop (disch := norm_num)
  exact P.differentiableAt.comp 0 (W.differentiableAt.comp 0 hmix)

theorem swap_gain (T : Tensor m n) (D : Tensor k n) {u : Vec m}
    (hu : ‖u‖=1) (v : Vec k) (t : ℝ) :
    energy (swapPath T D u v t) - energy T =
      (t*(2*⟪row T u,row D v⟫) + t^2*(‖row D v‖^2-‖row T u‖^2))/(1+t^2) := by
  rw [swapPath,replace_energy T hu,eq_div_iff (by positivity)]
  linarith only [mix_sq (row T u) (row D v) t]

theorem row_order (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    {u : Vec m} {v : Vec k} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ⟪row T u,row D v⟫=0 ∧ ‖row D v‖^2 ≤ ‖row T u‖^2 := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), Feasible (swapPath T D u v t) :=
    Eventually.of_forall fun t => controlled_feasible hn hw (swap_controlled T D hu hv t)
  let a := 2*⟪row T u,row D v⟫
  let c := ‖row D v‖^2-‖row T u‖^2
  let f := fun t : ℝ => (a+t*c)/(1+t^2)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have eq (t : ℝ) : t^1 * f t=energy (swapPath T D u v t)-energy T := by
    rw [swap_gain T D hu]
    unfold f a c
    ring
  have hf0 := third_odd h (swap_zero T D u v) (swap_diff T D u v) he
    (by decide : (1:ℕ)≤3) (by exact odd_one) hf (Eventually.of_forall eq)
  have ha : a=0 := by simpa [f] using hf0
  let g := fun t : ℝ => c/(1+t^2)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have eq' (t : ℝ) : t^2 * g t=energy (swapPath T D u v t)-energy T := by
    rw [←eq]
    unfold f g
    rw [ha]
    ring
  have hg0 := third_lower h (swap_zero T D u v) (swap_diff T D u v) he
    (by decide : (2:ℕ)≤3) hg (Eventually.of_forall eq')
  exact ⟨by unfold a at ha;linarith only [ha],sub_nonpos.mp (by simpa [g] using hg0 : c≤0)⟩

theorem swap_tie (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    {u : Vec m} {v : Vec k} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (he : ‖row D v‖^2=‖row T u‖^2) (t : ℝ) :
    energy (swapPath T D u v t)=energy T := by
  have h0 := (row_order hn hw h hu hv).1
  have ht := mix_sq (row T u) (row D v) t
  have eq : ‖mix (row T u) (row D v) t‖^2=‖row T u‖^2 := by
    apply mul_left_cancel₀ (by positivity : 1+t^2≠0)
    rw [ht,he,h0]
    ring
  rw [swapPath,replace_energy _ hu,eq,sub_add_cancel]

end
end StructureCompetition.BinaryMode
