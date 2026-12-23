module

public import StructureCompetition.BinaryForms.ExteriorBound

/-! For a nonharmonic frame the missing-arc number is positive; at large degrees the logarithmic lower bound is at least log d minus one. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d r : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

open Classical in
theorem CriticalFrame.arc_card (h : CriticalFrame d P b S) :
    (fullArcs d P b S).card≤(contacts d P).ncard := by
  rw [←h.active_count]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro v hv
    obtain ⟨g,_,hr⟩ := arc_mem.mp hv
    refine Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp g.right).resolve_left ?_,hr⟩
    exact ((h.bounds _ g.left).1.trans_lt g.lt).ne'
  intro u hu v hv
  exact (arc_mem.mp hu).1.unique_right (arc_mem.mp hv).1

theorem CriticalFrame.arc_lt (h : CriticalFrame d P b S) (hd : 3≤d) (hn : ¬Harmonic d P) :
    (fullArcs d P b S).card<d := by
  by_contra! hh
  exact hn (saturated_harmonic hd h.form h.unit.le h.varies
    (le_antisymm (contact_count h.form h.unit.le h.varies).2 (hh.trans h.arc_card)))

theorem lower_log_cost (hd : 6≤d) : log d-1≤log ((d:ℝ)-3+2/d) := by
  have he : (6:ℝ)≤d := by exact_mod_cast hd
  have hh : (d:ℝ)/2≤(d:ℝ)-3+2/d := by linarith only [he,show (0:ℝ)≤2/d by positivity]
  have ht := Real.log_le_log (by positivity) hh
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  linarith only [ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem Balanced.missing_arcs (h : Balanced d P) (hd : 6≤d)
    (hc : (critical d P).ncard=d) (hn : ¬Harmonic d P) :
    ∃ r : ℕ, 0<r ∧ r≤2*lostDirections d P ∧
      (r<d → log d-1≤exteriorCap d r) := by
  obtain ⟨hp,hu,_⟩ := supporting_iff.mpr h
  obtain ⟨b,S,hb⟩ := make_frame hp hu (varies_of_critical (by omega) hp hc) hc
  have hl := hb.arc_lt (by omega) hn
  refine ⟨_,Nat.sub_pos_of_lt hl,hb.missing.2,fun hr => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb.exterior_bound (by omega) h hn (by omega) hl
  exact (lower_log_cost hd).trans (h₁.trans h₂)

end
end StructureCompetition.BinaryForms
