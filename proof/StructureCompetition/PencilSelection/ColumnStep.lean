module

public import StructureCompetition.PencilSelection.GateRows

/-!
# Extending a folded pivot system by a fresh monic column

SEVEN-FLAG.md §1. Subtract the old pivot rows and normalize the
new vector. The old columns then clear its pivot once each. The
new pivot can occur below several old ones.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def insertColumn (e : ℕ → ℝ[X]) (z : ℕ) (w : ℝ[X]) (j : ℕ) : ℝ[X] :=
  if j = z then w else e j-C ((e j).coeff z)*w

def reducedColumn (D : Finset ℕ) (e : ℕ → ℝ[X]) (p : ℝ[X]) :=
  monicAt (rowRemainder D e p).natDegree (rowRemainder D e p)

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {z : ℕ} {w p : ℝ[X]}

theorem different_degrees (h : GateRows V D e) (hd : w.natDegree = z) (hz : z ∉ D)
    (hp : p ∈ augment V w) (hn : p ≠ 0) :
    p.natDegree ∈ insert z D := by
  obtain ⟨q,hq,c,rfl⟩ := mem_augment.mp hp
  by_cases hc : c = 0
  · simp only [hc,zero_smul,add_zero] at hn ⊢
    exact Finset.mem_insert_of_mem (h.shape q hq hn)
  have he : (c • w).natDegree = z := (natDegree_smul _ hc).trans hd
  by_cases hq' : q = 0
  · rw [hq',zero_add,he]
    exact Finset.mem_insert_self _ _
  have hi := h.shape q hq hq'
  rcases lt_or_gt_of_ne (show q.natDegree ≠ (c • w).natDegree by
    rw [he]; exact fun hv => hz (hv ▸ hi)) with hl|hl
  · rw [natDegree_add_eq_right_of_natDegree_lt hl,he]
    exact Finset.mem_insert_self _ _
  rw [natDegree_add_eq_left_of_natDegree_lt hl]
  exact Finset.mem_insert_of_mem hi

theorem GateRows.adjoin_column (h : GateRows V D e) (hz : z ∉ D)
    (hw : w.Monic) (hd : w.natDegree = z) (he : ∀ j ∈ D, w.coeff j = 0) :
    GateRows (augment V w) (insert z D) (insertColumn e z w) := by
  have ht : w.coeff z = 1 := hd ▸ hw.coeff_natDegree
  have hj (j : ℕ) (hj : j ∈ D) : j ≠ z := fun hh => hz (hh ▸ hj)
  refine ⟨fun _ hp hn => different_degrees h hd hz hp hn,?_,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [insertColumn,ite_eq_left rfl]; exact new_mem _ _
    rw [insertColumn,ite_eq_right (hj _ hi)]
    exact (augment V w).sub_mem (old_mem (h.stored _ hi)) (mul_C_mem _ (new_mem _ _))
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [insertColumn,ite_eq_left rfl]; exact hd.le
    rw [insertColumn,ite_eq_right (hj _ hi)]
    by_cases hc : (e i).coeff z = 0
    · rw [hc,map_zero,zero_mul,sub_zero]; exact h.bound i hi
    exact (natDegree_sub_le ..).trans (max_le (h.bound _ hi)
      ((natDegree_C_mul_le ..).trans (hd.trans_le ((le_natDegree_of_ne_zero hc).trans (h.bound _ hi)))))
  intro i hi' j hj'
  rcases Finset.mem_insert.mp hi' with rfl|hi
  · rw [insertColumn,ite_eq_left rfl]
    rcases Finset.mem_insert.mp hj' with rfl|hh
    · rw [ht,ite_eq_left rfl]
    rw [he _ hh,ite_eq_right (hj _ hh).symm]
  rw [insertColumn,ite_eq_right (hj _ hi),coeff_sub,coeff_C_mul]
  rcases Finset.mem_insert.mp hj' with rfl|hh
  · rw [ht,mul_one,sub_self,ite_eq_right (hj _ hi)]
  rw [he _ hh,mul_zero,sub_zero,h.diagonal _ hi _ hh]

theorem GateRows.new_column (h : GateRows V D e) (hp : p ∉ V) :
    let z := (rowRemainder D e p).natDegree
    let w := reducedColumn D e p
    w.Monic ∧ w.natDegree = z ∧ (∀ j ∈ D, w.coeff j = 0) ∧
    augment V p = augment V w ∧
    GateRows (augment V p) (insert z D) (insertColumn e z w) := by
  dsimp only
  obtain ⟨hn,hz⟩ := h.enter hp
  have hc : (rowRemainder D e p).coeff (rowRemainder D e p).natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  obtain ⟨hm,hd⟩ := monicAt_degree hc le_rfl
  have he (j) (hj : j ∈ D) : (reducedColumn D e p).coeff j = 0 := by
    rw [reducedColumn,monicAt,coeff_C_mul,h.rem_zero p hj,mul_zero]
  have eq : augment V p = augment V (reducedColumn D e p) := by
    rw [augment_eq (show p-rowRemainder D e p ∈ V by
      rw [rowRemainder,sub_sub_cancel];exact h.proj_mem p)]
    unfold reducedColumn monicAt
    rw [augment,augment,← smul_eq_C_mul,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero hc))]
  exact ⟨hm,hd,he,eq,eq.symm ▸ h.adjoin_column hz hm hd he⟩

end
end StructureCompetition.PencilSelection
