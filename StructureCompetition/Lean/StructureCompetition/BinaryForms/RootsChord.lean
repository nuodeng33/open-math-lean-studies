module

public import StructureCompetition.BinaryForms.RadiusChord

/-! Logarithmic interpolation for the modulus of any polynomial whose roots have unit modulus. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {z : ℂ} {b t : ℝ} {W : Multiset ℂ}

def radialProduct (W : Multiset ℂ) (z : ℂ) (t : ℝ) :=
  (W.map (fun w => radiusPoint z (tiltRadius t)-w)).prod

def radialSum (W : Multiset ℂ) (z : ℂ) (t : ℝ) :=
  (W.map (fun w => rootLog z w t)).sum

theorem radial_sum_eq (hw : ∀ w∈W, ‖w‖=1) (hz : ‖z‖=1) (ht : t∈Ioc (0:ℝ) 1) :
    0<‖radialProduct W z t‖ ∧
    radialSum W z t=W.card*log (1+t)+log ‖radialProduct W z t‖ := by
  induction W using Multiset.induction_on with
  | empty => simp [radialSum,radialProduct]
  | @cons w W ih =>
    obtain ⟨hp,he⟩ := ih (fun v hv => hw v (Multiset.mem_cons_of_mem hv))
    have hh := tilt_away hz (hw w (Multiset.mem_cons_self _ _)) ht
    simp only [radialSum,radialProduct,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,norm_mul] at hp he ⊢
    refine ⟨mul_pos hh hp,?_⟩
    rw [rootLog,he,Real.log_mul hh.ne' hp.ne']
    ring

theorem radial_sum_chord (hw : ∀ w∈W, ‖w‖=1) (hz : ‖z‖=1) (hb : b∈Ioo (0:ℝ) 1) :
    logChord b (radialSum W z) := by
  induction W using Multiset.induction_on with
  | empty =>
    simpa only [logChord,radialSum,Multiset.map_zero,Multiset.sum_zero] using logChord.const b 0
  | @cons w W ih =>
    have he := ih (fun v hv => hw v (Multiset.mem_cons_of_mem hv))
    have hh := (root_chord hz (hw w (Multiset.mem_cons_self _ _)) hb).add he
    simpa only [logChord,radialSum,Multiset.map_cons,Multiset.sum_cons] using hh

def tiltedLog (d : ℕ) (F : ℂ[X]) (z : ℂ) (t : ℝ) :=
  d*log (1+t)+log ‖F.eval (radiusPoint z (tiltRadius t))‖

theorem tilted_roots {F : ℂ[X]} (hf : F≠0) (hw : ∀ w∈F.roots, ‖w‖=1)
    (hz : ‖z‖=1) (ht : t∈Ioc (0:ℝ) 1) :
    tiltedLog F.natDegree F z t=log ‖F.leadingCoeff‖+radialSum F.roots z t := by
  have sp := IsAlgClosed.splits F
  obtain ⟨hp,he⟩ := radial_sum_eq hw hz ht
  unfold radialProduct at hp he
  rw [tiltedLog,sp.natDegree_eq_card_roots,sp.eval_eq_prod_roots,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hf)) hp.ne',he]
  ring

theorem tilted_chord {F : ℂ[X]} (hf : F≠0) (hw : ∀ w∈F.roots, ‖w‖=1)
    (hz : ‖z‖=1) (hb : b∈Ioo (0:ℝ) 1) :
    logChord b (tiltedLog F.natDegree F z) := by
  have hi : b∈Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have hl : b/4∈Ioc (0:ℝ) 1 := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  rw [logChord,tilted_roots hf hw hz hi,tilted_roots hf hw hz hl,
    tilted_roots hf hw hz (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)]
  exact (logChord.const b (log ‖F.leadingCoeff‖)).add (radial_sum_chord hw hz hb)

end
end StructureCompetition.BinaryForms
