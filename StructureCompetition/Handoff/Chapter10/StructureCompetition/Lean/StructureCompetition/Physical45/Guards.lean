module

public import StructureCompetition.Physical45.CommonChart

/-! NIL-PHYSICAL-44. All original strict tests remain strict on one open neighborhood of each admissible root. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Transition45 Marks45 Set Topology Filter
open scoped Polynomial
noncomputable section

def clearance (f : Chart → ℝ) (z : Chart) := 1-4*f z*interpolate z (f z) 0

lemma clearance_continuous {f : Chart → ℝ} (hf : Continuous f) :
    Continuous (clearance f) := by
  unfold clearance
  simp only [interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma pivot_continuous : Continuous (fun z : Chart => pivot z.1) := by
  unfold pivot shiftU shiftSq
  fun_prop

lemma plus_continuous : Continuous plus := by unfold plus discriminant;fun_prop

lemma minus_continuous : Continuous minus := by unfold minus discriminant;fun_prop

lemma strict_iff (z : Chart) : Strict z ↔ 0 < discriminant z ∧
    0 < clearance plus z ∧ 0 < clearance minus z ∧ pivot z.1 ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.distinct,h.split _ ((position_roots h.distinct.le).mpr (Or.inl rfl)),
      h.split _ ((position_roots h.distinct.le).mpr (Or.inr rfl)),h.fourth⟩
  rintro ⟨hd,hp,hq,ht⟩
  refine ⟨hd,fun v hv => ?_,ht⟩
  rcases (position_roots hd.le).mp hv with rfl|rfl
  · exact hp
  exact hq

theorem strict_open : IsOpen {z : Chart | Strict z} := by
  simp only [strict_iff]
  exact distinct_open.inter
    ((isOpen_lt continuous_const (clearance_continuous plus_continuous)).inter
      ((isOpen_lt continuous_const (clearance_continuous minus_continuous)).inter
        (isOpen_ne_fun pivot_continuous continuous_const)))

theorem guards_open : IsOpen (guards chart) :=
  strict_open.preimage (chart_smooth.continuous.comp continuous_snd)

end
end StructureCompetition.Physical45
