module

public import StructureCompetition.TranslatedMatrices.Polar

/-! One entry of the highest nonzero antidiagonal can be isolated by a low-degree test. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n} {A : Mat n} {i j : Fin n} {h : ℕ}

def low (n h : ℕ) := Finset.univ.filter fun j : Fin n => j.val ≤ h

def factors (W : Space n) (h : ℕ) (j : Fin n) :=
  pivots W ∪ (low n h).erase j

lemma low_card (n h : ℕ) : (low n h).card ≤ h+1 := by
  rw [← Finset.card_range (h+1)]
  exact Finset.card_le_card_of_injOn Fin.val
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ e => Fin.ext e)

lemma factor_count (W : Space n) (hj : j.val ≤ h) :
    (factors W h j).card ≤ finrank ℝ W + h := by
  have hh : j ∈ low n h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  refine (Finset.card_union_le _ _).trans ?_
  rw [pivot_card,Finset.card_erase_of_mem hh]
  have := low_card n h
  omega

lemma outside_both (ha : block A W i j ≠ 0) :
    cutoff (pivots W) i ≠ 0 ∧ cutoff (factors W h j) j ≠ 0 := by
  refine ⟨cutoff_ne (fun hi => ha (block_left A hi _)),cutoff_ne ?_⟩
  intro hj
  exact (Finset.mem_union.mp hj).elim (fun h' => ha (block_right A h' _))
    (Finset.notMem_erase _ _)

lemma isolate (W : Space n) (i j a b : Fin n)
    (he : a.val + b.val = i.val+j.val) (hne : ¬(a = i ∧ b = j)) :
    cutoff (factors W (i.val+j.val) j) b = 0 := by
  apply cutoff_zero
  refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by omega⟩⟩)
  intro hb
  exact hne ⟨Fin.ext (by omega),hb⟩

theorem highest (hn : ¬ Vanishes W A) :
    ∃ i j, block A W i j ≠ 0 ∧ ∀ a b, i.val+j.val < a.val+b.val → block A W a b = 0 := by
  have hh : ¬∀ i j, block A W i j = 0 := mt vanishes_of_block hn
  push Not at hh
  obtain ⟨u,v,hv⟩ := hh
  let s := Finset.univ.filter (fun z : Fin n × Fin n => block A W z.1 z.2 ≠ 0)
  have hs : s.Nonempty := ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨⟨i,j⟩,hij,hm⟩ := Finset.exists_max_image s (fun p => p.1.val + p.2.val) hs
  refine ⟨i,j,(Finset.mem_filter.mp hij).2,?_⟩
  intro a b hab
  by_contra h
  exact hab.not_ge (hm (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end

end StructureCompetition.TranslatedMatrices
