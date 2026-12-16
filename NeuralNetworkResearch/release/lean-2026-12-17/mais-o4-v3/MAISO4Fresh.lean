import MAISO4Rows

/-! # Tied single-column replacement
Exact rowwise frozen-input offsets do not change the retained Gram block;
they may differ between output rows, because the free biases do. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def swapIn (W : Net n m) (i : Fin m) (u : X n) : Net n m :=
  fun r => Function.update (W r) i (u r)

def perpendicular (W : Net n m) (i : Fin m) (u : X n) : Prop :=
  ∀ j, j ≠ i → u ⬝ᵥ W.col j = 0

theorem symmetry (W : Net n m) (i j : Fin m) :
    (W.transpose * W) i j = (W.transpose * W) j i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem unchanged (W : Net n m) {i j k : Fin m} (u : X n) (hj : j ≠ i) (hk : k ≠ i) :
    ((swapIn W i u).transpose * swapIn W i u) j k = (W.transpose * W) j k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, swapIn,
    Function.update_of_ne hj, Function.update_of_ne hk]

theorem self_gram (W : Net n m) (i : Fin m) (u : X n) :
    ((swapIn W i u).transpose * swapIn W i u) i i = u ⬝ᵥ u := by
  simp [Matrix.mul_apply,swapIn,dotProduct]

theorem off_gram {W : Net n m} {i j : Fin m} {u : X n} (ho : perpendicular W i u)
    (hj : j ≠ i) : ((swapIn W i u).transpose * swapIn W i u) i j = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, swapIn,
    Function.update_self, Function.update_of_ne hj]
  exact ho j hj

theorem swap_cap {W : Net n m} {i : Fin m} {u : X n} (hc : 0 ≤ c)
    (hcap : gramCap W c) (ho : perpendicular W i u) :
    gramCap (swapIn W i u) c := by
  intro j k hjk
  by_cases hj : j = i
  · subst j
    rw [off_gram ho (Ne.symm hjk),abs_zero]
    positivity
  by_cases hk : k = i
  · subst k
    rw [symmetry _ j i,off_gram ho hj,abs_zero]
    positivity
  rw [unchanged _ _ hj hk,unchanged _ _ hj hj,unchanged _ _ hk hk]
  exact hcap j k hjk

theorem swap_row {W : Net n m} {i j : Fin m} {u : X n} (ho : perpendicular W i u)
    (hj : j ≠ i) (b a : X m) (t : ℝ) (ha : a j = b j + (W.transpose * W) j i * t) :
    row S (swapIn W i u) a j =
      ∫ x, err ((W.transpose * W) j) (b j) j (Function.update x i t) ∂inputLaw m S := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [err]
  rw [Function.update_of_ne hj,split_affine _ _ _ i,freeze_affine,ha,
    symmetry (swapIn W i u) j i,off_gram ho hj,zero_mul,add_zero]
  have hs : ∑ k ∈ Finset.univ.erase i, ((swapIn W i u).transpose * swapIn W i u) j k * x k =
      ∑ k ∈ Finset.univ.erase i, (W.transpose * W) j k * x k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [unchanged _ _ hj (Finset.mem_erase.mp hk).1]
  rw [hs]

theorem replace_column {W : Net n m} {i : Fin m} {u : X n} (hS : 0 ≤ S) (hu : S ≤ 1)
    (b : X m) (ho : perpendicular W i u) (d : ℝ) :
    ∃ a : X m, a i = d ∧
      ∀ j, j ≠ i → row S (swapIn W i u) a j ≤ row S W b j := by
  choose t ht using fun j => good_slice hS hu i (err_cont ((W.transpose * W) j) (b j) j)
  let a := Function.update (fun j => b j + (W.transpose * W) j i * t j) i d
  refine ⟨a,Function.update_self _ _ _,fun j hj => ?_⟩
  rw [swap_row ho hj b _ (t j) (Function.update_of_ne hj _ _)]
  exact ht j

def optimum (S c : ℝ) (W : Net n m) (b : X m) : Prop :=
  gramCap W c ∧ tiedRisk S W b = frontier m n S c

theorem cap_lower {W : Net n m} (hcap : gramCap W c) (b : X m) :
    frontier m n S c ≤ tiedRisk S W b := by
  refine csInf_le ?_ ⟨W,b,hcap,rfl⟩
  refine ⟨0,?_⟩
  rintro z ⟨U,a,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => row_nonneg U a i

theorem cost_bound {W U : Net n m} {b a : X m} (h : optimum S c W b)
    (hU : gramCap U c) (i : Fin m) (ha : ∀ j, j ≠ i → row S U a j ≤ row S W b j) :
    row S W b i ≤ row S U a i := by
  have hle := h.2.trans_le (cap_lower hU a)
  rw [tied_total,tied_total,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (row S U a) (Finset.mem_univ i)] at hle
  have hs : ∑ j ∈ Finset.univ.erase i, row S U a j ≤ ∑ j ∈ Finset.univ.erase i, row S W b j :=
    Finset.sum_le_sum fun j hj => ha j (Finset.mem_erase.mp hj).1
  linarith

theorem exact_of_fresh {W : Net n m} {b : X m} {i : Fin m} {u : X n}
    (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (h : optimum S c W b)
    (ho : perpendicular W i u) (hn : u ⬝ᵥ u = 1) : row S W b i = 0 := by
  obtain ⟨a,ha,hd⟩ := replace_column hS hu.le b ho 0
  have h0 : row S (swapIn W i u) a i = 0 := by
    refine (row_zero_iff hS hu _ _ _).2 ⟨ha, fun k => ?_⟩
    by_cases hk : k = i
    · subst k; rw [if_pos rfl,self_gram,hn]
    · rw [if_neg hk,off_gram ho hk]
  exact le_antisymm ((cost_bound h (swap_cap hc h.1 ho) i hd).trans h0.le) (row_nonneg W b i)

theorem deleted_row (W : Net n m) {a : X m} {i : Fin m}
    (hS : 0 ≤ S) (hu : S ≤ 1) (ha : a i = (1 - S) / 2) :
    row S (swapIn W i 0) a i = variance S := by
  have hz (j : Fin m) : ((swapIn W i 0).transpose * swapIn W i 0) i j = 0 := by
    simp [Matrix.mul_apply,swapIn]
  have hp : 0 ≤ (1 - S) / 2 := by linarith
  simp only [row,err,affineRow,ha,hz,zero_mul,Finset.sum_const_zero,add_zero,relu,max_eq_right hp]
  rw [marginal_integral hS hu i (f := fun z => (z - (1 - S) / 2) ^ 2) (by fun_prop)]
  rw [integral_coordinateLaw hS hu (by fun_prop)]
  convert mean_prediction_loss S using 1
  ring

theorem row_upper {W : Net n m} {b : X m} (hS : 0 ≤ S) (hu : S ≤ 1)
    (hc : 0 ≤ c) (h : optimum S c W b) (i : Fin m) : row S W b i ≤ variance S := by
  have ho : perpendicular W i 0 := fun j _ => by simp
  obtain ⟨a,ha,hd⟩ := replace_column hS hu b ho ((1-S)/2)
  exact (cost_bound h (swap_cap hc h.1 ho) i hd).trans (deleted_row W hS hu ha).le

#print axioms exact_of_fresh
#print axioms row_upper

end
end MAIS.O4.Rank
