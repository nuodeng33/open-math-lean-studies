import MAISO4Rank

/-! # Deleting an exact singleton
This works with the original input law, not a hypothetical smaller model.
The hidden ambient dimension is unaltered; only the number of features changes. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def omitCol (W : Net n (m+1)) (i : Fin (m+1)) : Net n m :=
  fun r j => W r (i.succAbove j)

theorem omit_gram (W : Net n (m+1)) (i : Fin (m+1)) (j k : Fin m) :
    ((omitCol W i).transpose * omitCol W i) j k =
      (W.transpose * W) (i.succAbove j) (i.succAbove k) := rfl

theorem omit_loss {W : Net n (m+1)} {b : X (m+1)} (hS : 0 ≤ S) (hu : S < 1)
    (i : Fin (m+1)) (hi : row S W b i = 0) :
    tiedRisk S W b = tiedRisk S (omitCol W i) (b ∘ i.succAbove) := by
  letI := coordinateLaw_probability hS hu.le
  rw [tied_total,tied_total, Fin.sum_univ_succAbove (row S W b) i,hi,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : (W.transpose * W) (i.succAbove j) i = 0 := by
    rw [symmetry,((row_zero_iff hS hu W b i).mp hi).2, if_neg (Fin.succAbove_ne i j)]
  unfold row
  rw [integral_split_coord hS hu.le i (err_cont _ _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he (t : ℝ) :
      err ((W.transpose * W) (i.succAbove j)) (b (i.succAbove j)) (i.succAbove j)
        (Fin.insertNth i t y) =
      err (((omitCol W i).transpose * omitCol W i) j) ((b ∘ i.succAbove) j) j y := by
    unfold err affineRow
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_succAbove,hg,zero_mul,zero_add,omit_gram,Function.comp_apply]
  simp [he]

def detachable (W : Net n m) (b : X m) (S : ℝ) (z : X m) : Prop :=
  W.mulVec z = 0 ∧ (∑ i, z i ^ 2) = 1 ∧ ∀ i, z i = 0 → row S W b i = 0

def supportSize (z : X m) : ℕ := (Finset.univ.filter fun i => z i ≠ 0).card

theorem support_count (z : X m) :
    supportSize z = ∑ i, if z i ≠ 0 then 1 else 0 := by
  rw [← Finset.sum_filter]; simp [supportSize]

theorem omit_detachable {W : Net n (m+1)} {b z : X (m+1)}
    (hS : 0 ≤ S) (hu : S < 1) (h : detachable W b S z)
    (i : Fin (m+1)) (hi : z i = 0) :
    detachable (omitCol W i) (b ∘ i.succAbove) S (z ∘ i.succAbove) ∧
    supportSize (z ∘ i.succAbove) = supportSize z := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · ext r
    have h1 : ∑ k, W r k * z k = 0 := congrFun h.1 r
    rw [Fin.sum_univ_succAbove _ i,hi,mul_zero,zero_add] at h1
    exact h1
  · have h1 := h.2.1
    rw [Fin.sum_univ_succAbove _ i] at h1
    simpa [hi,Function.comp] using h1
  · intro j hj
    obtain ⟨hb,hg⟩ := (row_zero_iff hS hu W b (i.succAbove j)).mp (h.2.2 _ hj)
    refine (row_zero_iff hS hu _ _ _).mpr ⟨hb,fun k => ?_⟩
    rw [omit_gram,hg]
    simp
  · rw [support_count,support_count]
    conv_rhs => rw [Fin.sum_univ_succAbove _ i]
    simp [hi,Function.comp]

theorem reduce_three {m : ℕ} (hm : 3 ≤ m)
    {W : Net n m} {b z : X m} (hS : 0 ≤ S) (hu : S < 1)
    (h : detachable W b S z) (hk : supportSize z ≤ 3) :
    ∃ U : Net n 3, ∃ a w : X 3, U.mulVec w = 0 ∧ (∑ i, w i ^ 2) = 1 ∧
      tiedRisk S W b = tiedRisk S U a := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨W,b,z,h.1,h.2.1,rfl⟩
  | succ m hm ih =>
    have hz : ∃ i, z i = 0 := by
      by_contra! hh
      simp [supportSize,hh] at hk
      omega
    obtain ⟨i,hi⟩ := hz
    obtain ⟨hU,hs⟩ := omit_detachable hS hu h i hi
    obtain ⟨U,a,w,h1,h2,h3⟩ := ih hU (hs.trans_le hk)
    exact ⟨U,a,w,h1,h2,(omit_loss hS hu i (h.2.2 i hi)).trans h3⟩

#print axioms reduce_three

end
end MAIS.O4.Rank
