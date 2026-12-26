module

public import TensorFrontiers.TR19.Borsuk.Choice

/-! Borsuk–Ulam for continuous odd maps from real dimension four to real dimension three. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

open Filter Topology

theorem four_three_on (f : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (hc : ContinuousOn f {x | x ≠ 0}) (ho : ∀ x, x ≠ 0 → f (-x) = -f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! h
  have hf : ContinuousOn f shell := hc.mono (fun _ hx => shell_ne_zero hx)
  have hn : shell.Nonempty := ⟨_,patch_shell _ (point_mem ![true,true,true,true] 0)⟩
  obtain ⟨x,hx,hm⟩ := shell_compact.exists_isMinOn hn hf.norm
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr (h x (shell_ne_zero hx))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (shell_compact.uniformContinuousOn_of_continuous hf) ‖f x‖ hp
  have ht : Tendsto (fun r : ℕ => (15/16 : ℝ)^r*2) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 15/16)
        (by norm_num)).mul_const (2 : ℝ)
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  apply fan (L := fun u => label (f u)) (r := r)
  intro l hl
  constructor
  · intro u hi
    have hn' := shell_ne_zero (hl.inside u hi)
    rw [ho _ hn',label_neg _ (h u hn')]
  intro u hi v hj
  have hs := hu u (hl.inside _ hi) v (hl.inside _ hj) ((hl.diam u hi v hj).trans_lt hr)
  exact label_compatible _ _ (hs.trans_le (hm (hl.inside u hi)))

theorem four_three (f : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (hc : Continuous f) (ho : ∀ x, f (-x) = -f x) :
    ∃ x, x ≠ 0 ∧ f x = 0 :=
  four_three_on f hc.continuousOn (fun x _ => ho x)

end TensorFrontiers.TR19.Borsuk
