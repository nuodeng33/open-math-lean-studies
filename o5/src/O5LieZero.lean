module

public import O5LieClosure
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! A local zero-state uniqueness lemma using only a continuous path
and the interior equation, without differentiability assumptions at
the degenerate initial endpoint. -/
open Filter Set
open scoped Topology
namespace MAIS.O5Lie
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_on_short_interval {x v : ℝ → E} {L δ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hsmall : L*δ < 1)
    (hc : ContinuousOn x (Icc 0 δ)) (hx : x 0 = 0)
    (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt x (v t) t)
    (hb : ∀ t ∈ Ioc 0 δ, ‖v t‖ ≤ L * ‖x t‖) :
    ∀ t ∈ Icc 0 δ, x t = 0 := by
  obtain ⟨u,hu,hum⟩ := isCompact_Icc.exists_isMaxOn
    (s := Icc (0:ℝ) δ) ⟨0,le_rfl,hδ.le⟩ hc.norm
  let M := ‖x u‖
  have hM : 0 ≤ M := norm_nonneg _
  have hder (t : ℝ) (ht : t ∈ Ioc 0 δ) : ‖v t‖ ≤ L*M :=
    (hb t ht).trans (mul_le_mul_of_nonneg_left (hum ⟨ht.1.le,ht.2⟩) hL)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 δ) : ‖x t‖ ≤ L*M*t := by
    by_cases ht0 : t = 0
    · simp [ht0,hx]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hp : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (x 0)) := by
      have h0 := hc (0:ℝ) ⟨le_rfl,hδ.le⟩
      apply h0.tendsto.mono_left
      apply nhdsWithin_le_of_mem
      exact mem_of_superset (Ioo_mem_nhdsGT hδ) (fun _ h => ⟨h.1.le,h.2.le⟩)
    have h := (tendsto_const_nhds (x:=x t)).sub hp
    rw [hx,sub_zero] at h
    apply le_of_tendsto h.norm
    filter_upwards [Ioo_mem_nhdsGT htpos] with a ha
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := a) (b := t) (f := x) (f' := v) (C := L*M)
      (fun z hz => (hd z ⟨ha.1.trans_le hz.1,hz.2.trans ht.2⟩).hasDerivWithinAt)
      (fun z hz => hder z ⟨ha.1.trans_le hz.1,hz.2.le.trans ht.2⟩)
      t ⟨ha.2.le,le_rfl⟩
    exact hmv.trans (mul_le_mul_of_nonneg_left (sub_le_self t ha.1.le) (mul_nonneg hL hM))
  have htM : M ≤ (L*δ)*M := by
    have h := (hbound u hu).trans (mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hL hM))
    nlinarith only [h]
  have hzero : M = 0 := by
    by_contra hne
    exact (not_lt_of_ge htM) (by simpa using mul_lt_mul_of_pos_right hsmall (lt_of_le_of_ne hM (Ne.symm hne)))
  intro t ht
  exact norm_eq_zero.mp (le_antisymm ((hum ht).trans hzero.le) (norm_nonneg _))

end
end MAIS.O5Lie
#print axioms MAIS.O5Lie.zero_on_short_interval
