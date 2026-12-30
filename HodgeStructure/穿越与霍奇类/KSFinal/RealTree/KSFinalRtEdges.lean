import KSFinalRtForest

namespace KSFinal
namespace RealTree

open RealPairs

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def paired (y : Marks ι) : Marks ι :=
  fun u v => ∑ i, ∑ j, y i j * rect i i j u v

theorem paired_row (y : Marks ι) (u : ι) : ∑ v, paired y u v = 0 := by
  unfold paired
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum, (rect_balanced i i j).1 u, mul_zero]

omit [Fintype ι] in
theorem diff_sites {u v : ι} (n : u ≠ v) (i : ι) : delta i u * delta i v = 0 := by
  unfold delta
  split_ifs <;> simp_all

omit [Fintype ι] in
theorem paired_term {u v : ι} (n : u ≠ v) (i j : ι) :
    rect i i j u v = delta i u * delta j v + delta i v * delta j u := by
  unfold rect side
  rw [add_mul,mul_add,mul_add,diff_sites n,diff_sites n,zero_add,add_zero,mul_comm (delta j u)]

theorem paired_entry (y : Marks ι) {u v : ι} (n : u ≠ v) :
    paired y u v = y u v + y v u := by
  simp only [paired,paired_term n,mul_add,← mul_assoc,Finset.sum_add_distrib]
  simp [delta]

omit [DecidableEq ι] in
theorem recover_diagonal {x y : Marks ι} (rx : ∀ u, ∑ v, x u v = 0)
    (ry : ∀ u, ∑ v, y u v = 0)
    (a : ∀ u v, u ≠ v → x u v = y u v) : x = y := by
  classical
  funext u v
  by_cases n : u = v
  · subst v
    have q : ∑ j ∈ Finset.univ.erase u, x u j = ∑ j ∈ Finset.univ.erase u, y u j :=
      Finset.sum_congr rfl (fun j hj => a u j (Finset.mem_erase.mp hj).1.symm)
    have b := rx u
    have c := ry u
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),q] at b
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)] at c
    exact add_left_cancel (b.trans c.symm)
  exact a u v n

section Ordered
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def upper (x : Marks ι) : Marks ι := fun i j => if i < j then x i j else 0

theorem paired_exact {x : Marks ι} (h : Balanced x) (symm : ∀ i j, x i j = x j i) :
    paired (upper x) = x := by
  apply recover_diagonal (paired_row _) h.1
  intro u v n
  rw [paired_entry _ n]
  rcases lt_or_gt_of_ne n with lt | gt
  · simp [upper,lt,not_lt.mpr lt.le]
  · simp [upper,gt,not_lt.mpr gt.le,symm u v]

theorem forest_generation {E : ι → ι → Prop} (undirected : ∀ i j, E i j → E j i)
    (leaf : Forest E) {x : Marks ι} (h : Balanced x) (fit : Supported E x) :
    paired (upper x) = x ∧ (∀ i j, upper x i j ≠ 0 → E i j) := by
  refine ⟨paired_exact h (forest_symm undirected leaf h fit),?_⟩
  intro i j h'
  unfold upper at h'
  split at h'
  · rename_i n; exact fit _ _ n.ne h'
  contradiction

end Ordered

end RealTree
end KSFinal
