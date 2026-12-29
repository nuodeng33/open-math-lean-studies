module

public import RankCompetition.TR05.JetTriangleLiftTree
public import RankCompetition.TR05.JetTriangleFrame
public import RankCompetition.TR05.JetBinomialRealize
public import RankCompetition.TR05.JetBinomialMark4_4_6_7
public import RankCompetition.TR05.JetBinomialMark5_5_8_11
public import RankCompetition.TR05.JetBinomialMark4_6_7_10
public import RankCompetition.TR05.JetBinomialMark5_6_8_12
public import RankCompetition.TR05.JetBinomialMark6_6_8_15
public import RankCompetition.TR05.JetBinomialMark4_7_9_12
public import RankCompetition.TR05.JetBinomialMark6_7_12_18

/-!
Produce a full initial frame at the cost used by the branch test.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Triangle.Lift
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane
theorem mark_ok {a b c t : ℕ} (h : marked a b c t = true) :
    Binomial.Certified ![c,a,b] t ∧ 2 ≤ t := by
  simp only [marked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h
  all_goals obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  · exact ⟨Binomial.Mark4_4_6_7.result,by decide⟩
  · exact ⟨Binomial.Mark5_5_8_11.result,by decide⟩
  · exact ⟨Binomial.Mark4_6_7_10.result,by decide⟩
  · exact ⟨Binomial.Mark5_6_8_12.result,by decide⟩
  · exact ⟨Binomial.Mark6_6_8_15.result,by decide⟩
  · exact ⟨Binomial.Mark4_7_9_12.result,by decide⟩
  · exact ⟨Binomial.Mark6_7_12_18.result,by decide⟩

theorem local_frame (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (ha : n B.z ≤ n B.x) (hb : n B.x ≤ n B.y)
    (h : localFit (n B.x) (n B.y) (n B.z) k t = true) : ExistsAt p S t k := by
  simp only [localFit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (((⟨rfl,h⟩|⟨rfl,h⟩)|⟨rfl,h⟩)|⟨rfl,h⟩)|⟨rfl,h⟩
  · exact Binomial.triple p B (mark_ok h).2 (mark_ok h).1
  · exact straight p hn B hb h
  · exact straight p hn (MaxAxis.flip12 (MaxAxis.flip23 (MaxAxis.flip12 B))) (ha.trans hb) h
  · exact straight p hn (MaxAxis.flip12 (MaxAxis.flip23 B)) ha h
  obtain ⟨I,U,L,he,h₀⟩ := selected h
  apply Twin.enlarge (Twin.use_schedule p hn B hb he h₀)
  rw [Layout.label_count]
  refine (sum_le_sum (s:=univ) (g:=fun _ => 2) (fun i _ => ?_)).trans ?_
  · unfold Layout.multiplicity
    split <;> omega
  simp [he,mul_comm]

theorem index_eq (hn : ∀ i, 2 ≤ n i) (B : Three S) :
    (∑ i ∈ S, (n i-1))=n B.x+n B.y+n B.z-3 ∧
    (∏ i ∈ S, n i) = n B.x*n B.y*n B.z := by
  obtain ⟨hh,hf⟩ := MaxAxis.three_dims n B
  have := hn B.x
  have := hn B.y
  have := hn B.z
  exact ⟨by omega,hf⟩

theorem enter (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hc : 3 ≤ n B.z) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hw : n B.y+2 ≤ n B.x+n B.z) (hh : n B.x≠8 ∨ n B.y≠9 ∨ n B.z≠8)
    (tab : Covered 2 240) :
    ExistsAt p S (top (n B.x) (n B.y) (n B.z)) (budget (n B.x) (n B.y) (n B.z)) := by
  rcases at_top p hn B hc ha hb hw tab with h|h
  · obtain ⟨hh,hf⟩ := index_eq hn B
    rw [hh,hf,show n B.x+n B.y+n B.z-3+1=n B.x+n B.y+n B.z-2 by omega] at h
    exact h
  omega

theorem base_test (p : Full n) (hn : ∀ i, 2 ≤ n i) (B : Three S)
    (hc : 3 ≤ n B.z) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hw : n B.y+2 ≤ n B.x+n B.z) (tab : Covered 2 240)
    (h : base (n B.x) (n B.y) (n B.z) k t = true) : ExistsAt p S t k := by
  simp only [base,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ht,hu⟩,he⟩,rfl⟩|h
  · exact (enter p hn B hc ha hb hw (by omega) tab).down ht hu
  exact local_frame p hn B ha hb.le h

end Triangle.Lift

end RankCompetition.TR05.Jet
