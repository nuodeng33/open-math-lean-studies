module

public import StructureCompetition.BinaryForms.Spectral

/-! The two local problems use the same ambient space of real binary forms, with unrestricted coefficient perturbations. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

def LocalMinimum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ P≠0 ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q → Q≠0 →
    energy d (Q-P)<r → ratio d P≤ratio d Q

def LocalMaximum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ Feasible d P ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q →
    Feasible d Q → energy d (Q-P)<r → energy d Q≤energy d P

def StrictMaximum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ Feasible d P ∧ ∃ r : ℝ, 0<r ∧ ∀ Q, Form d Q →
    Feasible d Q → Q≠P → energy d (Q-P)<r → energy d Q<energy d P

def GlobalMaximum (d : ℕ) (P : ℝ[X]) :=
  Form d P ∧ Feasible d P ∧ ∀ Q, Form d Q → Feasible d Q → energy d Q≤energy d P

theorem StrictMaximum.localMax (h : StrictMaximum d P) : LocalMaximum d P := by
  obtain ⟨hp,hf,r,hr,hm⟩ := h
  refine ⟨hp,hf,r,hr,fun Q hq ht hd => ?_⟩
  by_cases e : Q=P
  · rw [e]
  exact (hm Q hq ht e hd).le

theorem GlobalMaximum.localMax (h : GlobalMaximum d P) : LocalMaximum d P :=
  ⟨h.1,h.2.1,1,zero_lt_one,fun Q hq ht _ => h.2.2 Q hq ht⟩

theorem LocalMinimum.scale (h : LocalMinimum d P) {a : ℝ} (ha : a≠0) :
    LocalMinimum d (a • P) := by
  obtain ⟨hp,hn,r,hr,hm⟩ := h
  refine ⟨hp.scale _,smul_ne_zero ha hn,a^2*r,mul_pos (sq_pos_of_ne_zero ha) hr,
    fun Q hq hne hd => ?_⟩
  have b := inv_ne_zero ha
  have hv : energy d (a⁻¹ • Q-P)<r := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero ha)).mp
    rwa [←energy_scale,smul_sub,smul_inv_smul₀ ha]
  rw [ratio_scale _ _ ha,←ratio_scale d Q b]
  exact hm _ (hq.scale _) (smul_ne_zero b hne) hv

theorem normalized_spectral (hp : Form d P) (hne : P≠0) :
    spectral d ((spectral d P)⁻¹ • P)=1 := by
  have h := spectral_pos hp hne
  rw [spectral_scale,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

theorem LocalMinimum.maximum (h : LocalMinimum d P) (hs : spectral d P=1) :
    LocalMaximum d P := by
  obtain ⟨hp,hn,r,hr,hm⟩ := h
  refine ⟨hp,hs.le,r,hr,fun Q hq hf hd => ?_⟩
  by_cases hne : Q=0
  · rw [(energy_zero_iff hq).mpr hne]
    exact energy_nonneg _ _
  have hv := pow_le_pow_left₀ (ratio_pos hp hn).le (hm Q hq hne hd) 2
  rw [ratio_sq,ratio_sq,hs,one_pow,div_le_div_iff₀ (energy_pos hp hn) (energy_pos hq hne),
    one_mul] at hv
  exact hv.trans (mul_le_of_le_one_left (energy_nonneg _ _)
    ((pow_le_pow_left₀ (spectral_nonneg _ _) hf 2).trans_eq (one_pow _)))

theorem energy_triangle (d : ℕ) (P Q : ℝ[X]) :
    energy d (P+Q) ≤ 2*(energy d P+energy d Q) := by
  have h := energy_nonneg d (P-Q)
  rw [energy_difference] at h
  have e := energy_step d P Q 1
  rw [one_smul] at e
  linarith only [h,e]

theorem normalize_distance (hs : spectral d P=1) (hq : 1/2≤spectral d Q) :
    energy d ((spectral d Q)⁻¹ • Q-P) ≤ 8*(1+energy d P)*energy d (Q-P) := by
  let s := spectral d Q
  have hz : 0<s := (by norm_num : (0:ℝ)<1/2).trans_le hq
  have hu : s⁻¹^2≤4 := by
    have h : s⁻¹≤2 := (inv_le_comm₀ hz (by norm_num)).mpr (by norm_num;exact hq)
    exact (pow_le_pow_left₀ (inv_pos.mpr hz).le h 2).trans_eq (by norm_num)
  have hm : (1-s)^2 ≤ energy d (Q-P) := by
    have q := spectral_distance d Q P
    rw [hs,abs_sub_comm] at q
    have h := pow_le_pow_left₀ (abs_nonneg _) q 2
    rwa [sq_abs,bombieri_sq] at h
  have eq : s⁻¹ • Q-P=s⁻¹ • ((Q-P)+(1-s) • P) := by
    rw [sub_smul,one_smul,←add_sub_assoc,sub_add_cancel,smul_sub,inv_smul_smul₀ hz.ne']
  change energy d (s⁻¹ • Q-P) ≤ _
  rw [eq,energy_scale]
  have hv := energy_triangle d (Q-P) ((1-s) • P)
  refine (mul_le_mul_of_nonneg_right hu (energy_nonneg _ _)).trans ?_
  rw [energy_scale] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hm (energy_nonneg d P)]

end
end StructureCompetition.BinaryForms
