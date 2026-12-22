module

public import StructureCompetition.BinaryForms.CriticalFrame

/-! Counting full arcs in the cyclic list, including the crossing of the projective chart boundary. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open scoped Classical
variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {v : ℝ × ℝ}

def fullArcs (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) :=
  (gaps (insert b S)).filter (fun u => Active d P u.1 ∧ Active d P u.2)

def lostDirections (d : ℕ) (P : ℝ[X]) := d-(contacts d P).ncard

theorem arc_mem : v∈fullArcs d P b S ↔
    Gap (insert b S) v ∧ Active d P v.1 ∧ Active d P v.2 := by
  rw [fullArcs,Finset.mem_filter,gap_mem]

theorem CriticalFrame.bounds (h : CriticalFrame d P b S) (x) (hx : x∈insert b S) :
    x∈Icc b (b+π) := by
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨le_rfl,by linarith only [pi_pos]⟩
  exact Ioc_subset_Icc_self (h.location _ hx)

theorem CriticalFrame.arc (h : CriticalFrame d P b S) (hv : v∈fullArcs d P b S) :
    FullArc d P v.1 v.2 := by
  obtain ⟨g,h₁,h₂⟩ := arc_mem.mp hv
  refine ⟨h.form,h.unit.le,h₁,h₂,g.lt,?_⟩
  intro t ht he
  have hh : t∈Ioc b (b+π) :=
    ⟨(h.bounds _ g.left).1.trans_lt ht.1,ht.2.le.trans (h.bounds _ g.right).2⟩
  exact g.outside ht (Finset.mem_insert_of_mem ((h.marks t).mpr ⟨hh,he⟩))

theorem CriticalFrame.gap_count (h : CriticalFrame d P b S) :
    (gaps (insert b S)).card=d := by
  rw [gap_card,Finset.card_insert_of_notMem h.base_notMem,Nat.add_sub_cancel,h.size]

theorem CriticalFrame.missing (h : CriticalFrame d P b S) :
    (fullArcs d P b S).card≤d ∧ d-(fullArcs d P b S).card≤2*lostDirections d P := by
  let G := gaps (insert b S)
  let L := G.filter (fun u => ¬Active d P u.1)
  let R := G.filter (fun u => ¬Active d P u.2)
  let I := S.filter (fun t => ¬Active d P t)
  have hv (x) (hx : x∈insert b S) (hn : ¬Active d P x) : x∈I :=
    Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hx).resolve_left (fun he => hn (he ▸ h.base)),hn⟩
  have hl : L.card≤I.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro v hu
      obtain ⟨hg,hn⟩ := Finset.mem_filter.mp hu
      exact hv _ (gap_mem.mp hg).left hn
    intro u hu v hw
    exact (gap_mem.mp (Finset.mem_filter.mp hu).1).unique (gap_mem.mp (Finset.mem_filter.mp hw).1)
  have hr : R.card≤I.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro v hu
      obtain ⟨hg,hn⟩ := Finset.mem_filter.mp hu
      exact hv _ (gap_mem.mp hg).right hn
    intro u hu v hw
    exact (gap_mem.mp (Finset.mem_filter.mp hu).1).unique_right
      (gap_mem.mp (Finset.mem_filter.mp hw).1)
  have hs : G ⊆ fullArcs d P b S ∪ (L∪R) := by
    intro u hu
    by_cases h₁ : Active d P u.1
    · by_cases h₂ : Active d P u.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,h₁,h₂⟩)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,h₂⟩))
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,h₁⟩))
  have hi : (contacts d P).ncard+I.card=d := by
    rw [←h.active_count,Finset.card_filter_add_card_filter_not,h.size]
  have he := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq h.gap_count,?_⟩
  have hg : G.card=d := h.gap_count
  unfold lostDirections
  have hu := Finset.card_union_le L R
  omega

end
end StructureCompetition.BinaryForms
