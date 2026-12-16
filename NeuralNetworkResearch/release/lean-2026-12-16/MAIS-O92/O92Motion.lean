import O92Clarke

/-! # MAIS-O92: scalar comparison along integral Clarke trajectories
Only open-interval inequalities are required; the end of a safe interval
can be a first potential exit time. -/
open Set Filter Topology MeasureTheory
open scoped Interval
namespace O92.Death
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : E → ℝ} {γ : ℝ → E} {a b : ℝ}

theorem bound (hf : Flow L γ) (ha : 0 ≤ a) (hab : a ≤ b) (φ : E →L[ℝ] ℝ)
    (c : ℝ) (hv : ∀ t ∈ Ioo a b, ∀ v : E, -v ∈ clarke L (γ t) → φ v ≤ c) :
    φ (γ b) - φ (γ a) ≤ (b-a)*c := by
  obtain ⟨_,v,hint,hd⟩ := hf
  obtain ⟨hi,he⟩ := hint a b ha hab
  have hi' : IntervalIntegrable (fun t => φ (v t)) volume a b :=
    ⟨φ.integrable_comp hi.1,φ.integrable_comp hi.2⟩
  have hn : (fun t => φ (v t)) ≤ᵐ[volume.restrict (Icc a b)] fun _ => c := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact hv t ht' (v t) (ht (ha.trans ht'.1.le))
  have hl := intervalIntegral.integral_mono_ae_restrict hab hi' intervalIntegrable_const hn
  rw [φ.intervalIntegral_comp_comm hi,← he,map_sub,intervalIntegral.integral_const,
      smul_eq_mul] at hl
  exact hl

theorem mono (hf : Flow L γ) (ha : 0 ≤ a) (hab : a ≤ b) (φ : E →L[ℝ] ℝ)
    (hv : ∀ t ∈ Ioo a b, ∀ v : E, -v ∈ clarke L (γ t) → φ v ≤ 0) :
    φ (γ b) ≤ φ (γ a) := by
  simpa only [mul_zero,sub_nonpos] using bound hf ha hab φ 0 hv

theorem fixed (hf : Flow L γ) (ha : 0 ≤ a) (hab : a ≤ b) (φ : E →L[ℝ] ℝ)
    (hv : ∀ t ∈ Ioo a b, ∀ v : E, -v ∈ clarke L (γ t) → φ v = 0) :
    φ (γ b) = φ (γ a) := by
  refine le_antisymm (mono hf ha hab φ fun t ht v h => (hv t ht v h).le) ?_
  have hh := mono hf ha hab (-φ) fun t ht v h => by simp [hv t ht v h]
  simpa using hh

theorem no_cross (hf : Flow L γ) (hb : 0 ≤ b) (φ : E →L[ℝ] ℝ) (h0 : 0 ≤ φ (γ 0))
    (hv : ∀ t ∈ Ioo 0 b, φ (γ t) < 0 → ∀ v : E, -v ∈ clarke L (γ t) → φ v = 0) :
    0 ≤ φ (γ b) := by
  let U := Icc 0 b ∩ (γ ⁻¹' (φ ⁻¹' (Ici 0)))
  have hu : IsClosed U := (hf.1.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_Ici.preimage φ.continuous)
  have hk : IsCompact U := isCompact_Icc.of_isClosed_subset hu inter_subset_left
  obtain ⟨a,ha,hmax⟩ := hk.exists_isMaxOn ⟨0,⟨le_rfl,hb⟩,h0⟩ continuousOn_id
  have he : φ (γ b) = φ (γ a) := by
    apply fixed hf ha.1.1 ha.1.2
    intro t ht
    have ht' : t ∈ Ioo 0 b := ⟨ha.1.1.trans_lt ht.1,ht.2⟩
    apply hv t ht'
    exact lt_of_not_ge fun hh => ht.1.not_ge (hmax (show t ∈ U from ⟨Ioo_subset_Icc_self ht',hh⟩))
  exact he.symm ▸ (show 0 ≤ φ (γ a) from ha.2)

end
end O92.Death
