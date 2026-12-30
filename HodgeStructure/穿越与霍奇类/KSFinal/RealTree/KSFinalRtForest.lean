import KSFinalRtParity

namespace KSFinal
namespace RealTree

open RealPairs

variable {ι : Type*}

/-- The elementary leaf characterization; only the nonempty induced
subgraphs of a finite graph need be checked. -/
def Forest (E : ι → ι → Prop) : Prop :=
  ∀ S : Set ι, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
    j ≠ i → k ≠ i → E i j → E i k → j = k

def Supported (E : ι → ι → Prop) (x : Marks ι) : Prop :=
  ∀ i j, i ≠ j → x i j ≠ 0 → E i j

def defect (x : Marks ι) : Marks ι := fun i j => x i j + x j i

theorem defect_self (x : Marks ι) (i : ι) : defect x i i = 0 := double_zero _

theorem defect_symm (x : Marks ι) (i j : ι) : defect x i j = defect x j i :=
  add_comm _ _

theorem defect_eq_zero (x : Marks ι) (i j : ι) :
    defect x i j = 0 ↔ x i j = x j i := by
  unfold defect
  rw [← neg_eq_iff_add_eq_zero, neg_self]

variable [Fintype ι]

theorem defect_sum {x : Marks ι} (h : Balanced x) (i : ι) : ∑ j, defect x i j = 0 := by
  simp [defect,Finset.sum_add_distrib,h.1 i,h.2 i]

theorem forest_symm {E : ι → ι → Prop} (undirected : ∀ i j, E i j → E j i)
    (leaf : Forest E) {x : Marks ι} (h : Balanced x) (fit : Supported E x) :
    ∀ i j, x i j = x j i := by
  classical
  intro u v
  rw [← defect_eq_zero]
  by_contra uv
  let S : Set ι := {i | ∃ j, defect x i j ≠ 0}
  have supp (i j : ι) (e : defect x i j ≠ 0) : i ≠ j ∧ E i j := by
    have n : i ≠ j := fun k => e (by rw [k, defect_self])
    refine ⟨n,?_⟩
    by_cases f : x i j = 0
    · exact undirected _ _ (fit _ _ n.symm fun g => e (by simp [defect,f,g]))
    exact fit _ _ n f
  obtain ⟨i,hi,uniq⟩ := leaf S ⟨u,v,uv⟩
  obtain ⟨j,hj⟩ := hi
  have mem (a : ι) (e : defect x i a ≠ 0) : a ∈ S :=
    ⟨i,by rw [defect_symm]; exact e⟩
  have other : ∀ k ∈ (Finset.univ : Finset ι), k ≠ j → defect x i k = 0 := by
    intro k _ ne
    by_contra hk
    exact ne (uniq k (mem k hk) j (mem j hj) (supp _ _ hk).1.symm
      (supp _ _ hj).1.symm (supp _ _ hk).2 (supp _ _ hj).2)
  have a := defect_sum h i
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) other] at a
  exact hj a

variable [DecidableEq ι]

def Star (o i j : ι) : Prop := i = o ∨ j = o

omit [Fintype ι] [DecidableEq ι] in
theorem star_forest (o : ι) : Forest (Star o) := by
  intro S ne
  by_cases large : ∃ i ∈ S, i ≠ o
  · obtain ⟨i,hi,h⟩ := large
    exact ⟨i,hi,fun j _ k _ _ _ p q => (p.resolve_left h).trans (q.resolve_left h).symm⟩
  obtain ⟨i,hi⟩ := ne
  have eq (a : ι) (ha : a ∈ S) : a = o := by
    by_contra e; exact large ⟨a,ha,e⟩
  exact ⟨i,hi,fun j hj k hk _ _ _ _ => (eq j hj).trans (eq k hk).symm⟩

theorem star_generation {x : Marks ι} (o : ι) (h : Balanced x)
    (fit : Supported (Star o) x) :
    x = fun u v => ∑ i, x i i * rect i i o u v := by
  conv_lhs => rw [← anchored_exact o h]
  funext u v
  unfold anchored
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ n
  by_cases e : x i j = 0
  · rw [e, zero_mul]
  rcases fit i j n.symm e with rfl | rfl <;> simp [(rect_degenerate _ _).1,
    (rect_degenerate _ _).2]

end RealTree
end KSFinal
