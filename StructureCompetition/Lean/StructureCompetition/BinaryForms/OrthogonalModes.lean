module

public import StructureCompetition.BinaryForms.FourierData

/-! Finite projective quadrature separates all d+1 signed Fourier modes, including the two extreme frequencies. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open ComplexConjugate

variable {d j k : ℕ}

theorem unique_char (hj : j∈Finset.range (d+1)) (hk : k∈Finset.range (d+1)) :
    cis ((mode d j-mode d k)*step (d+1))=1 ↔ j=k := by
  refine ⟨fun h => ?_,fun h => by rw [h,sub_self,zero_mul,cis_zero]⟩
  obtain ⟨n,hn⟩ := (cis_one_iff _).mp h
  rw [mode,mode,step] at hn
  have hp := pi_pos
  have hu : 0<((d+1:ℕ):ℝ) := by positivity
  field_simp at hn
  have hv : (k:ℝ)-j=n*((d+1:ℕ):ℝ) := by linarith only [hn]
  have h₀ : (k:ℤ)-j=n*((d+1:ℕ):ℤ) := by exact_mod_cast hv
  rw [Finset.mem_range] at hj hk
  rcases lt_trichotomy n 0 with he|he|he
  · have h₁ := mul_le_mul_of_nonneg_right (show n≤-1 by omega)
      (by positivity : (0:ℤ)≤((d+1:ℕ):ℤ))
    rw [neg_one_mul] at h₁
    omega
  · rw [he,zero_mul] at h₀
    omega
  have h₁ := mul_le_mul_of_nonneg_right (show 1≤n by omega)
    (by positivity : (0:ℤ)≤((d+1:ℕ):ℤ))
  rw [one_mul] at h₁
  omega

theorem mode_root (d j k : ℕ) :
    cis ((mode d j-mode d k)*step (d+1))^(d+1)=1 := by
  rw [←cis_mul,mul_left_comm,turns (Nat.succ_pos d),sub_mul,cis_sub,mode_pi,mode_pi,
    div_self (by positivity)]

theorem mixed_sample (d j k n : ℕ) :
    cis (mode d j*(n*step (d+1))) * conj (cis (mode d k*(n*step (d+1)))) =
      cis ((mode d j-mode d k)*step (d+1))^n := by
  rw [conj_cis,←cis_add,←cis_mul]
  congr 1
  ring

theorem mode_orthogonal (hj : j∈Finset.range (d+1)) (hk : k∈Finset.range (d+1)) :
    ∑ n∈Finset.range (d+1), cis (mode d j*(n*step (d+1))) *
      conj (cis (mode d k*(n*step (d+1))))=if j=k then ((d+1:ℕ):ℂ) else 0 := by
  classical
  simp only [mixed_sample,sum_unity (mode_root _ _ _),unique_char hj hk]

end
end StructureCompetition.BinaryForms
