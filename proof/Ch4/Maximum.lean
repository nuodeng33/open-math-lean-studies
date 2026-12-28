module

public import Ch4.Cone

@[expose] public section

/-! Chapter 4 §4.2. The same target is used in the three games. Restricting
the unit shell to exact degree 32 does not change its supremum. -/
namespace MultiplicationBudget.JointDensity
open Set Metric BCScalar Topology Filter
noncomputable section

def shell : Set Coefficients := Metric.sphere 0 1

theorem mem_shell {x : Coefficients} : x ∈ shell ↔ ‖x‖ = 1 := by
  simp only [shell, Metric.mem_sphere,dist_zero_right]

theorem shell_nonempty : shell.Nonempty :=
  (NormedSpace.sphere_nonempty (E := Coefficients)).mpr zero_le_one

def worst (K : Set Coefficients) : ℝ := sSup ((fun x => infDist x K) '' shell)

theorem attained (K : Set Coefficients) :
    ∃ x ∈ shell, infDist x K = worst K ∧ ∀ y ∈ shell, infDist y K ≤ infDist x K := by
  obtain ⟨x,hx,h⟩ := (isCompact_sphere (0 : Coefficients) 1).exists_isMaxOn
    shell_nonempty (continuous_infDist_pt K).continuousOn
  have hu : ∀ y ∈ shell, infDist y K ≤ infDist x K := fun _ hy => h hy
  refine ⟨x,hx,?_,hu⟩
  symm
  exact IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hu y hy⟩

theorem le_worst (K : Set Coefficients) (x : Coefficients) (hx : x ∈ shell) :
    infDist x K ≤ worst K := by
  obtain ⟨z,_,hz,h⟩ := attained K
  exact (h _ hx).trans_eq hz

theorem worst_le (K : Set Coefficients) (b : ℝ)
    (h : ∀ y ∈ shell, infDist y K ≤ b) : worst K ≤ b := by
  obtain ⟨z,hz,he,_⟩ := attained K
  exact he.symm.trans_le (h z hz)

theorem worst_nonneg (K : Set Coefficients) : 0 ≤ worst K := by
  obtain ⟨x,hx⟩ := shell_nonempty
  exact infDist_nonneg.trans (le_worst K x hx)

theorem worst_attained_three :
    ∃ y ∈ shell, worst (closure exactOutputs) =
      min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
        (BCWire.value .C y) ∧
      ∀ x ∈ shell, min (min (⨅ z : AScalar.Candidate, AScalar.score x z)
        (BCWire.value .B x)) (BCWire.value .C x) ≤
        min (min (⨅ z : AScalar.Candidate, AScalar.score y z) (BCWire.value .B y))
          (BCWire.value .C y) := by
  obtain ⟨y,hy,he,h⟩ := attained (closure exactOutputs)
  refine ⟨y,hy,he.symm.trans (single_target_minimum y),?_⟩
  intro x hx
  rw [← single_target_minimum, ← single_target_minimum]
  exact h _ hx

def exactShell := {x : Coefficients | x ∈ shell ∧ x (Fin.last 32) ≠ 0}

theorem exact_shell_dense {x : Coefficients} (hx : x ∈ shell) : x ∈ closure exactShell := by
  by_cases h : x (Fin.last 32) ≠ 0
  · exact subset_closure ⟨hx,h⟩
  let p : Coefficients := encode (fun _ => (1:ℝ))
  let g : ℝ → Coefficients := fun a => x + a • p
  let f : ℝ → Coefficients := fun a => ‖g a‖⁻¹ • g a
  have hg0 : g 0 = x := by simp [g]
  have hg : Continuous g := by unfold g; fun_prop
  have hn : ‖g 0‖ ≠ 0 := by rw [hg0,mem_shell.mp hx]; norm_num
  have hf : ContinuousAt f 0 :=
    (hg.continuousAt.norm.inv₀ hn).smul hg.continuousAt
  have h0 : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by rw [closure_compl_singleton]; trivial
  have hf0 : f 0 = x := by simp only [f,hg0,mem_shell.mp hx,inv_one,one_smul]
  have hs : f '' ({0}ᶜ : Set ℝ) ⊆ exactShell := by
    rintro _ ⟨a,ha,rfl⟩
    have hg' : g a (Fin.last 32) = a := by
      change x (Fin.last 32) + a*1 = a
      rw [not_ne_iff.mp h,zero_add,mul_one]
    have hg0' : g a ≠ 0 := by
      intro he
      rw [he] at hg'
      exact ha hg'.symm
    have hn' := norm_pos_iff.mpr hg0'
    refine ⟨mem_shell.mpr ?_,?_⟩
    · rw [show f a = ‖g a‖⁻¹ • g a from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn'),inv_mul_cancel₀ hn'.ne']
    change ‖g a‖⁻¹ * g a (Fin.last 32) ≠ 0
    rw [hg']
    exact mul_ne_zero (inv_ne_zero hn'.ne') ha
  exact hf0 ▸ closure_mono hs (mem_closure_image hf h0)

theorem shell_supremum (K : Set Coefficients) :
    IsLUB ((fun x => infDist x K) '' exactShell) (worst K) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact le_worst K x hx.1
  intro b hb
  apply worst_le
  intro x hx
  have hs : exactShell ⊆ {y | infDist y K ≤ b} := fun y hy => hb ⟨y,hy,rfl⟩
  exact closure_minimal hs (isClosed_le (continuous_infDist_pt K) continuous_const)
    (exact_shell_dense hx)

theorem dSix_iff_zero : dSix = 32 ↔ worst (closure exactOutputs) = 0 := by
  rw [Classify32.dSix_eq_32_iff_three_charts]
  constructor
  · intro h
    refine le_antisymm ((shell_supremum _).2 ?_) (worst_nonneg _)
    rintro _ ⟨x,hx,rfl⟩
    have hm := (encode_mem_exact_iff (encode.symm x)).mpr (h _ hx.2)
    rw [encode.apply_symm_apply] at hm
    exact (infDist_zero_of_mem hm).le
  intro h v hv
  have hn : 0 < ‖encode v‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he : v = 0 := encode.injective (hz.trans (map_zero encode).symm)
    exact hv (congrFun he (Fin.last 32))
  have hu : ‖encode v‖⁻¹ • encode v ∈ shell := by
    rw [mem_shell,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have he := le_worst (closure exactOutputs) _ hu
  rw [h,dominant_homogeneous] at he
  have hz := nonpos_of_mul_nonpos_right he (abs_pos.mpr (inv_ne_zero hn.ne'))
  exact (encode_mem_exact_iff v).mp ((isClosed_closure.mem_iff_infDist_zero
    (charts_nonempty.mono charts_subset_exact).closure).mpr (le_antisymm hz infDist_nonneg))

#print axioms shell
#print axioms mem_shell
#print axioms shell_nonempty
#print axioms worst
#print axioms attained
#print axioms le_worst
#print axioms worst_le
#print axioms worst_nonneg
#print axioms worst_attained_three
#print axioms exactShell
#print axioms exact_shell_dense
#print axioms shell_supremum
#print axioms dSix_iff_zero
end
end MultiplicationBudget.JointDensity
