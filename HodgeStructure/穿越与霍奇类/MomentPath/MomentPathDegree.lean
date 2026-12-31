import MomentPathMain
noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

open Polynomial
variable {K : Type*} [Field K] (d : Fin n → K) (B : Sq K n)

theorem entry_bound (i j : Fin n) : (param d B i j).natDegree ≤ 1 := by
  unfold param
  rw [of_apply]
  apply natDegree_add_le_of_degree_le
  · simp
  apply natDegree_mul_le.trans
  simp

theorem power_bound (k : ℕ) (i j : Fin n) :
    ((param d B ^ k) i j).natDegree ≤ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro l _
    exact natDegree_mul_le.trans (Nat.add_le_add (ih i l) (entry_bound d B l j))

theorem column_bound (i j : Fin n) : (columns d B i j).natDegree ≤ j.val :=
  natDegree_sum_le_of_forall_le Finset.univ (fun l => (param d B ^ j.val) i l) fun l _ => power_bound d B j.val i l

theorem degree_bound :
    (witness d B).natDegree ≤ n*(n-1)/2 := by
  rw [witness,det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le ..).trans
  apply (natDegree_prod_le ..).trans
  rw [← Finset.sum_range_id n,← Fin.sum_univ_eq_sum_range (fun i => i) n]
  exact Finset.sum_le_sum fun i _ => column_bound d B (σ i) i

theorem hit {d : Fin n → K} (h : Function.Injective d) (samples : Finset K)
    (hs : n*(n-1)/2 < samples.card) :
    ∃ t ∈ samples, IsUnit (orbit (line d B t) 1 n) := by
  classical
  have hl := (Multiset.toFinset_card_le (witness d B).roots).trans
    ((card_roots' _).trans (degree_bound d B))
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hl hs)
  refine ⟨t,ht,?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← read_witness]
  intro he'
  exact he (Multiset.mem_toFinset.mpr ((mem_roots (witness_ne h B)).mpr he'))

end MomentPath
