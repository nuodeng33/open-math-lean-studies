module
public import StructureCompetition.Physical45.FiveBound
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
namespace StructureCompetition.Physical45.Radial
noncomputable section
open Set
theorem candidate_card : candidate.card=5 := by
 classical
 have cont : Continuous marks5 := by unfold marks5;fun_prop
 obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo (f := marks5) (show (-1/4:ℝ) ≤ -1/5 by norm_num)
   cont.continuousOn (show 0 ∈ Ioo (marks5 (-1/4)) (marks5 (-1/5)) by constructor <;> norm_num [marks5])
 obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo' (f := marks5) (show (-1/6:ℝ) ≤ -1/7 by norm_num)
   cont.continuousOn (show 0 ∈ Ioo (marks5 (-1/7)) (marks5 (-1/6)) by constructor <;> norm_num [marks5])
 obtain ⟨c,hc,ec⟩ := intermediate_value_Ioo (f := marks5) (show (1/4:ℝ) ≤ 1/3 by norm_num)
   cont.continuousOn (show 0 ∈ Ioo (marks5 (1/4)) (marks5 (1/3)) by constructor <;> norm_num [marks5])
 obtain ⟨d,hd,ed⟩ := intermediate_value_Ioo' (f := marks5) (show (1/2:ℝ) ≤ 1 by norm_num)
   cont.continuousOn (show 0 ∈ Ioo (marks5 (1)) (marks5 (1/2)) by constructor <;> norm_num [marks5])
 obtain ⟨e,he,ee⟩ := intermediate_value_Ioo (f := marks5) (show (1:ℝ) ≤ 2 by norm_num)
   cont.continuousOn (show 0 ∈ Ioo (marks5 (1)) (marks5 (2)) by constructor <;> norm_num [marks5])
 let s : Finset ℝ := {a,b,c,d,e}
 have inc : s ⊆ candidate := by
  intro t ht
  simp only [s, Finset.mem_insert,Finset.mem_singleton] at ht
  apply (candidate_spec _).mpr
  rcases ht with rfl|rfl|rfl|rfl|rfl
  all_goals assumption
 have hab : a≠b := ne_of_lt (by linarith [ha.2,hb.1])
 have hac : a≠c := ne_of_lt (by linarith [ha.2,hc.1])
 have had : a≠d := ne_of_lt (by linarith [ha.2,hd.1])
 have hae : a≠e := ne_of_lt (by linarith [ha.2,he.1])
 have hbc : b≠c := ne_of_lt (by linarith [hb.2,hc.1])
 have hbd : b≠d := ne_of_lt (by linarith [hb.2,hd.1])
 have hbe : b≠e := ne_of_lt (by linarith [hb.2,he.1])
 have hcd : c≠d := ne_of_lt (by linarith [hc.2,hd.1])
 have hce : c≠e := ne_of_lt (by linarith [hc.2,he.1])
 have hde : d≠e := ne_of_lt (by linarith [hd.2,he.1])
 have hs : s.card=5 := by simp [s,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
 exact le_antisymm candidate_at_most (hs ▸ Finset.card_le_card inc)
#print axioms candidate_card
end
end StructureCompetition.Physical45.Radial

