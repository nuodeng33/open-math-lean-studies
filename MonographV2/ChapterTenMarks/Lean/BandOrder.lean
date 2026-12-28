import CircleCuts
import Mathlib.Topology.Order.Lattice
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Finset Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open Classical
variable {C : Type*} [TopologicalSpace C]
variable {n : ℕ}
def heightSubsets (k : Fin n) : Finset (Finset (Fin n)) := univ.powersetCard (k.val+1)
theorem heightSubsets_nonempty (k : Fin n) : (heightSubsets k).Nonempty :=
  powersetCard_nonempty.mpr (by simp)
theorem heightSubset_nonempty (k : Fin n) (s : ↥(heightSubsets k)) : s.val.Nonempty :=
  card_pos.mp (by rw [(mem_powersetCard.mp s.property).2];omega)
def blockMax (f : Fin n → C → ℝ) (k : Fin n) (s : ↥(heightSubsets k)) (x : C) : ℝ :=
  s.val.sup' (heightSubset_nonempty k s) (fun i => f i x)
def orderedHeight (f : Fin n → C → ℝ) (k : Fin n) (x : C) : ℝ :=
  (heightSubsets k).attach.inf' (by exact attach_nonempty_iff.mpr (heightSubsets_nonempty k)) (fun s => blockMax f k s x)

theorem orderedHeight_continuous (f : Fin n → C → ℝ) (hf : ∀ i,Continuous (f i)) (k : Fin n) :
    Continuous (orderedHeight f k) := by
  have hm (s : ↥(heightSubsets k)) : Continuous (blockMax f k s) := by
    have h := Continuous.finset_sup' (heightSubset_nonempty k s) (fun i _ => hf i)
    convert h using 1
    funext x; rw [Finset.sup'_apply];rfl
  have hi := Continuous.finset_inf' (attach_nonempty_iff.mpr (heightSubsets_nonempty k)) (fun s _ => hm s)
  convert hi using 1
  funext x;rw [Finset.inf'_apply];rfl

def lowerLabels (f : Fin n → C → ℝ) (x : C) (y : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => f i x < y)
def weakLowerLabels (f : Fin n → C → ℝ) (x : C) (y : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => f i x ≤ y)

theorem orderedHeight_lt_iff (f : Fin n → C → ℝ) (k : Fin n) (x : C) (y : ℝ) :
    orderedHeight f k x < y ↔ k.val+1 ≤ (lowerLabels f x y).card := by
  unfold orderedHeight
  rw [inf'_lt_iff]
  constructor
  · rintro ⟨s,_,hs⟩
    have hs' := (sup'_lt_iff (heightSubset_nonempty k s)).mp hs
    have sub : s.val ⊆ lowerLabels f x y := fun i hi => mem_filter.mpr ⟨mem_univ _,hs' i hi⟩
    rw [←(mem_powersetCard.mp s.property).2]
    exact card_le_card sub
  · intro h
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq h
    let t : ↥(heightSubsets k) := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
    refine ⟨t,mem_attach _ _,?_⟩
    apply (sup'_lt_iff (heightSubset_nonempty k t)).mpr
    intro i hi
    exact (mem_filter.mp (hs hi)).2

theorem orderedHeight_le_iff (f : Fin n → C → ℝ) (k : Fin n) (x : C) (y : ℝ) :
    orderedHeight f k x ≤ y ↔ k.val+1 ≤ (weakLowerLabels f x y).card := by
  unfold orderedHeight
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := exists_mem_eq_inf' (s:=(heightSubsets k).attach)
      (attach_nonempty_iff.mpr (heightSubsets_nonempty k)) (fun s=>blockMax f k s x)
    rw [he] at h
    have hs' := (sup'_le_iff (heightSubset_nonempty k s) _).mp h
    have sub : s.val ⊆ weakLowerLabels f x y := fun i hi => mem_filter.mpr ⟨mem_univ _,hs' i hi⟩
    rw [←(mem_powersetCard.mp s.property).2]
    exact card_le_card sub
  · intro h
    obtain ⟨s,hs,he⟩ := exists_subset_card_eq h
    let t : ↥(heightSubsets k) := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
    apply (inf'_le (fun s=>blockMax f k s x) (mem_attach _ t)).trans
    apply (sup'_le_iff (heightSubset_nonempty k t) _).mpr
    intro i hi
    exact (mem_filter.mp (hs hi)).2

theorem orderedHeight_mono (f : Fin n → C → ℝ) (x : C) :
    Monotone (fun k => orderedHeight f k x) := by
  intro i j hij
  rw [orderedHeight_le_iff]
  have h := (orderedHeight_le_iff f j x (orderedHeight f j x)).mp le_rfl
  exact (Nat.add_le_add_right hij 1).trans h

theorem orderedHeight_attained (f : Fin n → C → ℝ) (k : Fin n) (x : C) :
    ∃ i, orderedHeight f k x=f i x := by
  obtain ⟨s,_,hs⟩ := exists_mem_eq_inf' (s:=(heightSubsets k).attach)
      (attach_nonempty_iff.mpr (heightSubsets_nonempty k)) (fun s=>blockMax f k s x)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (heightSubset_nonempty k s) (fun i=>f i x)
  exact ⟨i,hs.trans hi⟩

theorem label_count_at_tie (f : Fin n → C → ℝ) (x : C) (y : ℝ) (k : Fin n) :
    orderedHeight f k x=y ↔ (lowerLabels f x y).card≤k.val ∧ k.val<(weakLowerLabels f x y).card := by
  have e : y ≤ orderedHeight f k x ↔ (lowerLabels f x y).card≤k.val := by
    rw [←not_lt,orderedHeight_lt_iff]
    omega
  rw [le_antisymm_iff,orderedHeight_le_iff,e]
  omega

#print axioms orderedHeight_continuous
#print axioms orderedHeight_lt_iff
#print axioms label_count_at_tie
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
