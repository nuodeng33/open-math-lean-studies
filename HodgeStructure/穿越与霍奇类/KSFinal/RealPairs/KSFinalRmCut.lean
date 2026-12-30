import KSFinalRmLocal

namespace KSFinal
namespace RealPairs

variable {ι : Type*} [Fintype ι]

theorem level_le (a b : Counts ι) : level a b ≤ separate a b := by
  exact max_le (Finset.sum_le_sum fun i _ => le_max_left _ _)
    (Finset.sum_le_sum fun i _ => le_max_right _ _)

theorem imbalance (a b : Counts ι) (h : level a b < separate a b) :
    (∃ i, b i < a i) ∧ (∃ j, a j < b j) := by
  unfold level at h
  constructor
  · by_contra! e
    have z : separate a b = total b :=
      Finset.sum_congr rfl fun i _ => max_eq_right (e i)
    omega
  · by_contra! e
    have z : separate a b = total a :=
      Finset.sum_congr rfl fun i _ => max_eq_left (e i)
    omega

variable [DecidableEq ι]

omit [Fintype ι] in
theorem shift_spike {a : Counts ι} {i : ι} (h : 2 ≤ a i) :
    a - spike i 2 + spike i 2 = a := by
  funext j
  by_cases e : j = i
  · subst j; simp [spike,h]
  · simp [spike,e]

theorem total_drop {a : Counts ι} {i : ι} (h : 2 ≤ a i) :
    total a = total (a - spike i 2) + 2 := by
  have z := congrArg total (shift_spike h)
  rwa [total_add, total_spike, eq_comm] at z

theorem cut {a b : Counts ι} (h : Aligned a b) (gap : level a b < separate a b) :
    ∃ (i j : ι) (u v : Counts ι), i ≠ j ∧ Aligned u v ∧
      u + spike i 2 = a ∧ v + spike j 2 = b ∧
      level a b = level u v + 2 ∧ separate a b = separate u v + 4 := by
  obtain ⟨⟨i, hi⟩, ⟨j,hj⟩⟩ := imbalance a b gap
  have n : i ≠ j := by intro e; rw [e] at hi; omega
  have ii : b i + 2 ≤ a i := by have := h i; omega
  have jj : a j + 2 ≤ b j := by have := h j; omega
  have ia : 2 ≤ a i := by omega
  have jb : 2 ≤ b j := by omega
  let u := a - spike i 2
  let v := b - spike j 2
  refine ⟨i,j,u,v,n,?_,shift_spike ia,shift_spike jb,?_,?_⟩
  · intro k
    by_cases e : k = i
    · subst k
      have p := h i
      conv_lhs at p => lhs; rw [← Nat.sub_add_cancel ia]
      simpa [u,v,spike,n] using p
    by_cases e' : k = j
    · subst k
      have p := h j
      conv_rhs at p => lhs; rw [← Nat.sub_add_cancel jb]
      simpa [u,v,spike,n.symm] using p
    simpa [u,v,spike,e,e'] using h k
  · unfold level u v
    have := total_drop ia
    have := total_drop jb
    omega
  · have f (k : ι) : max (a k) (b k) = max (u k) (v k) + spike i 2 k + spike j 2 k := by
      by_cases e : k = i
      · subst k; simp [u,v,spike,n]; omega
      by_cases e' : k = j
      · subst k; simp [u,v,spike,n.symm]; omega
      simp [u,v,spike,e,e']
    calc
      separate a b = separate u v + total (spike i 2) + total (spike j 2) := by
        unfold total separate
        rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => f k
      _ = _ := by rw [total_spike,total_spike]

end RealPairs
end KSFinal
