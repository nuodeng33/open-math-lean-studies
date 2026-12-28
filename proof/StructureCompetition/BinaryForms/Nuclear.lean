module

public import StructureCompetition.BinaryForms.ContactCone

/-! The symmetric nuclear norm as the exact support function of the spectral ball for the Bombieri pairing. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]}

def nuclearValues (d : ℕ) (P : ℝ[X]) :=
  {x : ℝ | ∃ Q, Form d Q ∧ Feasible d Q ∧ pair d P Q=x}

def nuclear (d : ℕ) (P : ℝ[X]) := sSup (nuclearValues d P)

theorem nuclear_max (d : ℕ) (P : ℝ[X]) : IsGreatest (nuclearValues d P) (nuclear d P) := by
  let S := mesh (d+1)
  obtain ⟨B,hb,he⟩ := cardinal_forms (mesh_mem (d+1)) (mesh_card (Nat.succ_pos d))
  have hf : Continuous (fun x => pair d P (synth S B x)) := by
    simp only [pair,synth,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul]
    fun_prop
  have eq : nuclearValues d P=(fun x => pair d P (synth S B x)) '' sampleBall d S B := by
    ext y
    constructor
    · rintro ⟨Q,hq,hg,rfl⟩
      have hh : synth S B (traceForm d Q)=Q := (he Q hq).symm
      have h (t) := abs_le.mp ((trace_le d Q t).trans hg)
      exact ⟨traceForm d Q,⟨⟨fun t => (h t).1,fun t => (h t).2⟩,
        by simp only [Set.mem_ofPred_eq,hh,hg]⟩,by simp only [hh]⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,synth_form hb _ _,hx.2,rfl⟩
  rw [nuclear,eq]
  exact ((sampleBall_compact _ _ _).image hf).isGreatest_sSup
    ((sampleBall_nonempty _ _ _).image _)

theorem pair_le_nuclear (P : ℝ[X]) (hq : Form d Q) (hf : Feasible d Q) :
    pair d P Q≤nuclear d P :=
  (nuclear_max d P).2 ⟨Q,hq,hf,rfl⟩

theorem pair_abs_nuclear (P : ℝ[X]) (hq : Form d Q) (hf : Feasible d Q) :
    |pair d P Q|≤nuclear d P := by
  refine abs_le.mpr ⟨?_,pair_le_nuclear P hq hf⟩
  have hh := pair_le_nuclear P (hq.scale (-1)) (by simpa [Feasible,spectral_neg] using hf)
  rwa [pair_scale_right,neg_one_mul,neg_le] at hh

theorem nuclear_nonneg (d : ℕ) (P : ℝ[X]) : 0≤nuclear d P := by
  have hf := axis_spectral d 0
  exact (abs_nonneg _).trans (pair_abs_nuclear P (axis_form _ _) hf.le)

theorem nuclear_add (d : ℕ) (P Q : ℝ[X]) :
    nuclear d (P+Q)≤nuclear d P+nuclear d Q := by
  obtain ⟨R,hr,hf,he⟩ := (nuclear_max d (P+Q)).1
  rw [←he,pair_add]
  exact add_le_add (pair_le_nuclear _ hr hf) (pair_le_nuclear _ hr hf)

theorem nuclear_scale (d : ℕ) (P : ℝ[X]) (c : ℝ) :
    nuclear d (c • P)=|c| * nuclear d P := by
  obtain ⟨Q,hq,hf,he⟩ := (nuclear_max d (c • P)).1
  obtain ⟨R,hr,hg,hh⟩ := (nuclear_max d P).1
  apply le_antisymm
  · rw [←he,pair_scale]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (pair_abs_nuclear _ hq hf) (abs_nonneg _)
  have hv := pair_abs_nuclear (c • P) hr hg
  rwa [pair_scale,abs_mul,hh,abs_of_nonneg (nuclear_nonneg _ _)] at hv

theorem norm_duality (hp : Form d P) :
    energy d P≤spectral d P*nuclear d P := by
  by_cases hz : P=0
  · rw [(energy_zero_iff hp).mpr hz]
    exact mul_nonneg (spectral_nonneg _ _) (nuclear_nonneg _ _)
  have h := pair_le_nuclear P (hp.scale _) (normalized_spectral hp hz).le
  rw [pair_scale_right,inv_mul_le_iff₀ (spectral_pos hp hz)] at h
  exact h

theorem nuclear_zero (hp : Form d P) : nuclear d P=0 ↔ P=0 := by
  constructor
  · intro he
    have hu := norm_duality hp
    rw [he,mul_zero] at hu
    exact (energy_zero_iff hp).mp (le_antisymm hu (energy_nonneg _ _))
  rintro rfl
  simpa using nuclear_scale d (0 : ℝ[X]) 0

end
end StructureCompetition.BinaryForms
