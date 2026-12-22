module

public import StructureCompetition.BinaryForms.Basis

/-! The radial points are strict local maxima. Every constant local maximum is one of them. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P Q : ℝ[X]}

theorem LocalMaximum.unit (h : LocalMaximum d P) : spectral d P = 1 := by
  apply le_antisymm h.2.1
  by_contra! he
  have hv (t) (ht : t∈contacts d P) : False :=
    ((trace_le d P t).trans_lt he).ne ht.2
  have hu := h.rotating (atom_form d 1 0) (show Form d 0 by simp [Form])
    (fun t ht => (hv t ht).elim)
  rw [energy_atom d (by norm_num : (1:ℝ)^2+0^2=1)] at hu
  norm_num [pair] at hu

theorem energy_swap (d : ℕ) (P Q : ℝ[X]) : energy d (P-Q)=energy d (Q-P) := by
  rw [energy_difference,energy_difference,pair_comm]
  ring

theorem energy_neg (d : ℕ) (P : ℝ[X]) : energy d (-P)=energy d P := by
  simpa using energy_scale d P (-1)

theorem spectral_neg (d : ℕ) (P : ℝ[X]) : spectral d (-P)=spectral d P := by
  simpa using spectral_scale d P (-1)

theorem StrictMaximum.neg (h : StrictMaximum d P) : StrictMaximum d (-P) := by
  obtain ⟨hp,hf,r,hr,hm⟩ := h
  refine ⟨by simpa using hp.scale (-1),by rwa [Feasible,spectral_neg],r,hr,
    fun Q hq hv ne hd => ?_⟩
  rw [energy_neg,←energy_neg d Q]
  apply hm (-Q) (by simpa using hq.scale (-1)) (by rwa [Feasible,spectral_neg])
    (fun e => ne (by rw [←e,neg_neg]))
  rw [show -Q-P=-(Q- -P) by ring,energy_neg]
  exact hd

theorem radial_strict (n : ℕ) : StrictMaximum (2*n) (radial n) := by
  have hn : 2*n<2*n+1 := Nat.lt_succ_self _
  have hm := moment_positive hn
  obtain ⟨r,hr,hh⟩ := finite_bound (mesh_mem (2*n+1)) (mesh_card (Nat.zero_lt_of_lt hn))
    (inv_pos.mpr hm)
  refine ⟨radial_form n,(radial_spectral n).le,r,hr,fun Q hq hf ne hd => ?_⟩
  have he := hh (radial n-Q) ((radial_form n).sub hq) ((energy_swap _ _ _).trans_lt hd)
    (fun s _ => by
      rw [trace_sub,radial_trace,sub_nonneg]
      exact (le_abs_self _).trans ((trace_le _ _ _).trans hf))
  rw [←radial_pair hn,mul_comm (moment n _),mul_assoc,mul_inv_cancel₀ hm.ne',mul_one] at he
  have hp := energy_pos ((radial_form n).sub hq) (sub_ne_zero.mpr ne.symm)
  have eq := energy_difference (2*n) (radial n) (radial n-Q)
  rw [sub_sub_cancel] at eq
  linarith only [he,hp,eq]

theorem radial_local_minimum (n : ℕ) : LocalMinimum (2*n) (radial n) :=
  (radial_strict n).localMax.minimum (radial_spectral n)

theorem constant_maximum (h : LocalMaximum d P) (hc : ¬Nonconstant d P) :
    ∃ n : ℕ, d=2*n ∧ (P=radial n ∨ P= -radial n) := by
  have hu := h.unit
  obtain ⟨n,hn⟩ := (Nat.even_or_odd d).resolve_right
    (fun ho => hc (odd_nonconstant h.1 (spectral_unit_ne hu) ho))
  rw [←two_mul] at hn
  subst d
  refine ⟨n,rfl,?_⟩
  have he := constant_even h.1 hc
  rw [he,spectral_scale,radial_spectral,mul_one] at hu
  rcases eq_or_eq_neg_of_abs_eq hu with h₁|h₁
  · left
    rwa [h₁,one_smul] at he
  right
  rwa [h₁,neg_one_smul] at he

end
end StructureCompetition.BinaryForms
