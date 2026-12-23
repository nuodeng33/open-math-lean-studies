module

public import StructureCompetition.BinaryForms.RootsChord

/-! Apply the chord inequality to the compressed angular derivative and bound its far endpoint by the energy. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b t : ℝ} {z : ℂ}

theorem CriticalFrame.mode_degree (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) :
    (criticalModes d A).natDegree=d := by
  have hp := h.top_positive
  rw [ha.amplitude] at hp
  have hn : A 0≠0 := norm_pos_iff.mp (by linarith only [hp])
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (by omega))
  rw [criticalModes_coeff _ le_rfl,Nat.sub_self,diffMode,mode,Nat.cast_zero,mul_zero,sub_zero,
    Complex.ofReal_natCast]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hn (by positivity)) Complex.I_ne_zero) (by positivity)

theorem CriticalFrame.mode_chord (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) (hz : ‖z‖=1) (ht : t∈Ioo (0:ℝ) 1) :
    logChord t (tiltedLog d (criticalModes d A) z) := by
  have hn : criticalModes d A ≠ 0 := fun he => by
    have hh := h.mode_degree hd ha
    rw [he,natDegree_zero] at hh
    omega
  have hw (w) (hw : w∈(criticalModes d A).roots) : ‖w‖=1 := by
    by_contra ne
    exact h.criticalModes_ne hd ha ne ((Polynomial.mem_roots hn).mp hw)
  have hh := tilted_chord hn hw hz ht
  rwa [h.mode_degree hd ha] at hh

theorem CriticalFrame.endpoint (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) (hb : Balanced d P) (z : ℂ) :
    tiltedLog d (criticalModes d A) z 1≤log (energy d P) := by
  have hp := h.top_positive
  have he := zero_lt_one.trans_le hb.energy_one
  have hh := Real.log_le_log hp hb.top_test
  rw [Real.log_div he.ne' (by positivity),Real.log_pow,Nat.cast_sub hd,Nat.cast_one] at hh
  rw [tiltedLog,show tiltRadius 1=0 by norm_num [tiltRadius],radiusPoint,
    Complex.ofReal_zero,zero_mul,ha.criticalModes_center hd,
    Real.log_div hp.ne' (by norm_num),one_add_one_eq_two]
  linarith only [hh]

end
end StructureCompetition.BinaryForms
