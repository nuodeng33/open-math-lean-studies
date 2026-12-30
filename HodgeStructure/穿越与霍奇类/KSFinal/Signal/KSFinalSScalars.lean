import KSFinalSCells

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)

def sample (x : QMat) : ℚ := ((testUnit⁻¹).val*x).trace/32

theorem sample_zero : sample 0=0 := by simp [sample]

theorem sample_one : sample (Actual.factor*trial)=1 := by
  rw [sample,← testUnit_val,Units.inv_mul,Matrix.trace_one]
  norm_num [KSFull.C]

def first : Actual.O →ₗ[ℚ] ℚ where
  toFun M := sample (Actual.factor*M trial)
  map_add' M N := by
    simp only [sample,LinearMap.add_apply,mul_add,Matrix.trace_add,add_div]
  map_smul' c M := by
    simp only [sample,LinearMap.smul_apply,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
      RingHom.id_apply,mul_div_assoc]

def second : Actual.O →ₗ[ℚ] ℚ where
  toFun M := sample (M (Actual.factor*trial))
  map_add' M N := by simp only [sample,LinearMap.add_apply,mul_add,Matrix.trace_add,add_div]
  map_smul' c M := by
    simp only [sample,LinearMap.smul_apply,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
      RingHom.id_apply,mul_div_assoc]

def gap := second-first

include hd in
theorem gap_free (M : Actual.O) (hm : M∈background ℝ d) : gap M=0 := by
  change sample (M (Actual.factor*trial))-sample (Actual.factor*M trial)=0
  rw [(uniform_pair ℝ hd).2.2 _ hm,sub_self]

include hd in
theorem target_scalars : first (wanted d)=0 ∧ gap (wanted d)=1 := by
  obtain ⟨ha,hb,_⟩ := uniform_pair ℝ hd
  have he : first (wanted d)=0 := by
    change sample (Actual.factor*wanted d trial)=0
    rw [ha,mul_zero,sample_zero]
  refine ⟨he,?_⟩
  rw [gap,LinearMap.sub_apply,he,sub_zero]
  change sample (wanted d (Actual.factor*trial))=1
  rw [hb,sample_one]

abbrev restriction := reduce (system hd) χ skew B 0

theorem restriction_free : restriction hd B∈background ℝ d := by
  rw [background_eq ℝ hd]
  exact reduce_mem (system hd) χ skew B 0

theorem restriction_trial : restriction hd B trial=trial := by
  let F := system hd
  let J := adjoint χ skew
  have hf (i) : J.ρ (F.E i)=F.E i := (adjoint_fixed χ skew _).mpr (compatible hd i)
  have ht : F.signs fiveᶜ trial := by
    intro i
    unfold trial
    rw [← steady hd five (by decide +kernel),F.word_sign,
      show Family.label five=fiveᶜ from ite_eq_right (by decide +kernel)]
  have hs : J.ρ trial=trial := by
    unfold trial
    rw [← steady hd five (by decide +kernel),F.reverse_word J hf,
      show five.card=5 by decide +kernel]
    norm_num [Family.revSign,F]
  rw [restriction,reduce_sign F χ skew hf B (by decide) (by decide) 0 _ _ ht,
    ite_eq_left (by decide +kernel : active (0:Axis) fiveᶜ),J.mask_fixed hs]

theorem restriction_factor : restriction hd B (Actual.factor*trial)=Actual.factor*trial := by
  rw [(uniform_pair ℝ hd).2.2 _ (restriction_free hd B),restriction_trial]

theorem restriction_scalars : first (restriction hd B)=1 ∧ gap (restriction hd B)=0 := by
  refine ⟨?_,gap_free hd _ (restriction_free hd B)⟩
  change sample (Actual.factor*restriction hd B trial)=1
  rw [restriction_trial,sample_one]

theorem gap_eval (M : Actual.O) : gap M=sample (M (Actual.factor*trial))-
    sample (Actual.factor*M trial) := rfl

theorem restriction_gap : gap (restriction hd B*wanted d*restriction hd B)=1 := by
  simp only [gap_eval,mul_apply_eq_comp]
  obtain ⟨ha,hb,_⟩ := uniform_pair ℝ hd
  rw [restriction_trial hd B,ha,map_zero,mul_zero,sample_zero,sub_zero,
    restriction_factor hd B,hb,restriction_factor hd B,sample_one]

end Signal
end
end KSFinal
