module

public import StructureCompetition.BinaryMode.LargeOutput
public import StructureCompetition.BinaryMode.Completion

/-! Pass from local ratio minimality to local energy maximality on the spectral unit ball. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n}

def EnergyMaximum (T : Tensor m n) : Prop :=
  ∀ᶠ U in 𝓝 T, Feasible U → energy U ≤ energy T

theorem spectral_scale (hn : 0<n) (a : ℝ) (T : Tensor m n) :
    spectral (a • T) = ‖a‖*spectral T := by
  obtain ⟨u,v,hx,hy,h⟩ := exists_contact hn T
  obtain ⟨x,y,hu,hv,he⟩ := exists_contact hn (a • T)
  change ‖a • T (x ⊗ₜ[ℝ] y)‖=_ at he
  have lb := test_le (a • T) hx hy
  change ‖a • T (u ⊗ₜ[ℝ] v)‖ ≤ _ at lb
  rw [norm_smul,h] at lb
  rw [norm_smul] at he
  exact le_antisymm (he.symm.trans_le
    (mul_le_mul_of_nonneg_left (test_le T hu hv) (norm_nonneg _))) lb

theorem spectral_normalized (hn : 0<n) (ht : T≠0) :
    spectral ((spectral T)⁻¹ • T)=1 := by
  rw [spectral_scale hn,norm_inv,Real.norm_eq_abs,
    abs_of_pos (spectral_pos hn ht),inv_mul_cancel₀ (spectral_pos hn ht).ne']

theorem normalized_maximum (hn : 0<n) (h : LocalMinimum T) :
    EnergyMaximum ((spectral T)⁻¹ • T) := by
  let a := spectral T
  let S := a⁻¹ • T
  have ha : 0<a := spectral_pos hn h.1
  have he : a • S = T := smul_inv_smul₀ ha.ne' T
  have c : Continuous (fun U : Tensor m n => a • U) := by fun_prop
  have l : ∀ᶠ U in 𝓝 T, U≠0 → ratio T ≤ ratio U :=
    eventually_nhdsWithin_iff.mp h.2
  have e : Tendsto (fun U : Tensor m n => a • U) (𝓝 S) (𝓝 T) := he ▸ c.continuousAt
  change ∀ᶠ U in 𝓝 S, Feasible U → energy U ≤ energy S
  filter_upwards [e.eventually l] with U hu
  intro hb
  by_contra! hi
  have hs : spectral (a • U) ≤ spectral T := by
    rw [spectral_scale hn,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le hb
  have hgt : energy T<energy (a • U) := by
    rw [←he,energy_smul a S,energy_smul a U]
    exact mul_lt_mul_of_pos_left hi (sq_pos_of_pos ha)
  have hne := energy_improves hn h.1 hs hgt
  exact hne.2.not_ge (hu hne.1)

theorem maximum_tie (h : EnergyMaximum T) :
    ∀ᶠ U in 𝓝 T, energy U = energy T → EnergyMaximum U := by
  filter_upwards [eventually_eventually_nhds.mpr h] with U hu
  intro eq
  change ∀ᶠ V in 𝓝 U, Feasible V → energy V ≤ energy U
  rw [eq]
  exact hu

theorem global_of_normalized (hn : 0<n) (hm : n≤m) (ht : T≠0)
    (eq : energy ((spectral T)⁻¹ • T) = capacity m n) : GlobalMinimum T := by
  have hp := spectral_pos hn ht
  rw [energy_smul,inv_pow,mul_comm,←div_eq_mul_inv,div_eq_iff (pow_ne_zero 2 hp.ne')] at eq
  exact (global_iff_energy hn hm ht).mpr eq

end
end StructureCompetition.BinaryMode
