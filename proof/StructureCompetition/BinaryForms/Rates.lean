module

public import StructureCompetition.BinaryForms.TensorCases

/-! Pointwise lower and upper rates of decrease on Bombieri balls, including their behavior under scaling. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d q : ℕ} {P Q : ℝ[X]} {a : ℝ}

def Improves (d : ℕ) (P : ℝ[X]) (q : ℕ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ Q, Form d Q ∧ Q≠0 ∧
    bombieri d (Q-P)≤δ ∧ c*δ^q≤ratio d P-ratio d Q

def ImprovementLimit (d : ℕ) (P : ℝ[X]) (q : ℕ) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ Q, Form d Q → Q≠0 →
    bombieri d (Q-P)≤δ → ratio d P-ratio d Q≤C*δ^q

def EnergyGain (d : ℕ) (P : ℝ[X]) (q : ℕ) :=
  ∃ b : ℝ, 0<b ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ Q, Form d Q ∧
    bombieri d (Q-P)≤δ ∧ spectral d Q^2*energy d P+b*δ^q≤energy d Q

theorem shrink_radius (ha : 0<a) :
    Tendsto (fun δ : ℝ => δ/a) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun δ : ℝ => δ/a) := by fun_prop
    simpa only [zero_div] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact div_pos hδ ha

theorem Improves.scale (h : Improves d P q) (ha : a≠0) : Improves d (a • P) q := by
  obtain ⟨c,hc,h⟩ := h
  have hb := abs_pos.mpr ha
  refine ⟨c/|a|^q,by positivity,?_⟩
  filter_upwards [(shrink_radius hb).eventually h] with δ hδ
  obtain ⟨Q,hq,hn,hv,he⟩ := hδ
  refine ⟨a • Q,hq.scale _,smul_ne_zero ha hn,?_,?_⟩
  · rw [←smul_sub,bombieri_scale,mul_comm]
    exact (le_div_iff₀ hb).mp hv
  rw [ratio_scale _ _ ha,ratio_scale _ _ ha]
  exact le_trans (by rw [div_pow];exact le_of_eq (by ring)) he

theorem ImprovementLimit.scale (h : ImprovementLimit d P q) (ha : a≠0) :
    ImprovementLimit d (a • P) q := by
  obtain ⟨C,hC,h⟩ := h
  have hb := abs_pos.mpr ha
  refine ⟨C/|a|^q,by positivity,?_⟩
  filter_upwards [(shrink_radius hb).eventually h] with δ hδ Q hq hn hd
  have he := hδ _ (hq.scale _) (smul_ne_zero (inv_ne_zero ha) hn) (by
    rw [←inv_smul_smul₀ ha P,←smul_sub,bombieri_scale,abs_inv,inv_mul_le_iff₀ hb,
      mul_div_cancel₀ _ hb.ne']
    exact hd)
  rw [ratio_scale _ _ (inv_ne_zero ha),div_pow] at he
  rw [ratio_scale _ _ ha]
  exact he.trans_eq (by ring)

end
end StructureCompetition.BinaryForms
