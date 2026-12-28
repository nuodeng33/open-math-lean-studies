module

public import StructureCompetition.BinaryMode.Interpolation

/-! Every nonglobal tensor with m at least 2n admits a strict improving path. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T U : Tensor m n}

theorem energy_improves (hn : 0<n) (ht : T≠0)
    (hs : spectral U ≤ spectral T) (he : energy T < energy U) :
    U≠0 ∧ ratio U < ratio T := by
  have ep : 0 < energy T := lt_of_le_of_ne (energy_nonneg _)
    (Ne.symm ((energy_zero_iff T).not.mpr ht))
  have eu := ep.trans he
  have hu := (energy_zero_iff U).not.mp eu.ne'
  refine ⟨hu,(sq_lt_sq₀ (ratio_pos hn hu).le (ratio_pos hn ht).le).mp ?_⟩
  rw [ratio_sq,ratio_sq,div_lt_div_iff₀ eu ep]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (spectral_nonneg hn U) hs 2) ep.le)
      (mul_lt_mul_of_pos_left he (sq_pos_of_pos (spectral_pos hn ht)))

theorem local_obstruction (hn : 0<n) (h : LocalMinimum T)
    (A : ℝ → Tensor m n) (ha : Continuous A) (h0 : A 0=T)
    (imp : ∀ t ∈ Set.Ioc (0:ℝ) 1, spectral (A t) ≤ spectral T ∧ energy T < energy (A t)) :
    False := by
  have hl : ∀ᶠ Z in 𝓝 T, Z≠0 → ratio T ≤ ratio Z :=
    eventually_nhdsWithin_iff.mp h.2
  have ht : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 T) := h0 ▸ ha.continuousWithinAt
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Set.Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,hlo,hhi⟩ := ((ht.eventually hl).and hp).exists
  obtain ⟨hne,hlt⟩ := energy_improves hn h.1 (imp t hhi).1 (imp t hhi).2
  exact hlt.not_ge (hlo hne)

theorem large_improving_path (hn : 0<n) (hm : 2*n≤m) (ht : T≠0)
    (ng : ¬ GlobalMinimum T) :
    ∃ A : ℝ → Tensor m n, Continuous A ∧ A 0=T ∧
      ∀ t ∈ Set.Ioc (0:ℝ) 1, spectral (A t) ≤ spectral T ∧ energy T < energy (A t) := by
  have hd : finrank ℝ (Domain n) ≤ finrank ℝ (Vec m) := by rwa [finrank_domain,finrank_vec]
  obtain ⟨A,ha,h0,hs⟩ := gram_interpolation T hd (spectral T)
  refine ⟨A,ha,h0,fun t ht' => ?_⟩
  have hb : t∈Set.Icc (0:ℝ) 1 := ⟨ht'.1.le,ht'.2⟩
  constructor
  · apply (spectral_le_iff hn _ _).mpr
    intro x hx y hy
    apply (sq_le_sq₀ (norm_nonneg _) (spectral_nonneg hn _)).mp
    rw [hs t hb,TensorProduct.norm_tmul,hx,hy]
    have g := mul_nonneg (sub_nonneg.mpr ht'.2) (deficit_nonneg T hx hy)
    linarith only [g]
  have hlt : energy T < 2*(n:ℝ)*(spectral T)^2 := by
    refine lt_of_le_of_ne (energy_le T) ?_
    intro he
    apply ng
    rw [global_iff_energy hn (by omega) ht,capacity,ite_eq_right (by omega : ¬(m=n ∧ Odd n))]
    exact he
  let b := stdOrthonormalBasis ℝ (Domain n)
  have e : energy (A t) = (1-t)*energy T + t*(spectral T)^2*(2*n) := by
    rw [energy_basis (A t) b,energy_basis T b]
    simp_rw [hs t hb,OrthonormalBasis.norm_eq_one,one_pow,mul_one]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp
    ring
  linarith only [e,mul_pos ht'.1 (sub_pos.mpr hlt)]

theorem large_local_iff_global (hn : 0<n) (hm : 2*n≤m) :
    LocalMinimum T ↔ GlobalMinimum T := by
  refine ⟨fun h => ?_,global_is_local⟩
  by_contra ng
  obtain ⟨A,ha,h0,imp⟩ := large_improving_path hn hm h.1 ng
  exact local_obstruction hn h A ha h0 imp

end
end StructureCompetition.BinaryMode
