import BRowSectionUnique
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R]

lemma coeff_mul_next_bound {p q : R[X]} {m n : ℕ}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (hm : 0<m) (hn : 0<n) :
    (p*q).coeff (m+n-1)=p.coeff m*q.coeff (n-1)+p.coeff (m-1)*q.coeff n := by
  classical
  rw [coeff_mul]
  have hsub : ({(m,n-1),(m-1,n)} : Finset (ℕ×ℕ)) ⊆ Finset.antidiagonal (m+n-1) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    all_goals rw [Finset.mem_antidiagonal]; simp; omega
  have h := Finset.sum_subset hsub (f:=fun z : ℕ×ℕ => p.coeff z.1*q.coeff z.2) ?_
  · rw [← h,Finset.sum_insert,Finset.sum_singleton]
    simp
    omega
  · intro z hz hnz
    obtain ⟨i,j⟩:=z
    rw [Finset.mem_antidiagonal] at hz
    change i+j = m+n-1 at hz
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or] at hnz
    by_cases hi : m < i
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),zero_mul]
    by_cases hj : n < j
    · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj),mul_zero]
    exfalso
    have hCases : (i=m ∧ j=n-1)∨(i=m-1∧j=n) := by omega
    exact hCases.elim hnz.1 hnz.2

lemma coeff_eq_zero_above {p : R[X]} {k n : ℕ} (hp : p.natDegree≤n) (hk : n<k) :
    p.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk)

lemma degree_drop_of_coeff {p : R[X]} {n : ℕ} (hp : p.natDegree≤n) (hc : p.coeff n=0)
    (hn : 0<n) : p.natDegree≤n-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases h : k=n
  · simpa [h] using hc
  exact coeff_eq_zero_above hp (by omega)

lemma bound_add_same {p q : R[X]} {n : ℕ} (hp : p.natDegree≤n) (hq : q.natDegree≤n) :
    (p+q).natDegree≤n := (natDegree_add_le _ _).trans (max_le hp hq)
lemma bound_sub_same {p q : R[X]} {n : ℕ} (hp : p.natDegree≤n) (hq : q.natDegree≤n) :
    (p-q).natDegree≤n := (natDegree_sub_le _ _).trans (max_le hp hq)

end
end MultiplicationBudget.BRowBridge
