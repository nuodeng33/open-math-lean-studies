import SheetsColumns

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def atom (M B : Tab ι) (i j : ι) : Tab ι :=
    B i j • vecMulVec (M.col i) (M.col j)

def half (e : ι ↪ ℕ) (M B : Tab ι) (i j : ι) : Tab ι :=
    (if e i ≤ e j then atom M B i j else 0) +
    (if e i < e j then atom M B j i else 0)

omit [Fintype ι] [DecidableEq ι] in
theorem half_mem (e : ι ↪ ℕ) (M B : Tab ι) (hb : Bᵀ = B) {a : ℤ}
    {L : Submodule ℤ (ι → ℤ)} {S : Submodule ℤ (Tab ι)}
    (h : accepts L S a) (hc : ∀ i, a • M.col i ∈ L) (i j : ι) :
    a • half e M B i j ∈ S := by
  have hy : B j i = B i j := congrArg (fun W => W i j) hb
  rcases lt_trichotomy (e i) (e j) with hlt|heq|hgt
  · rw [half, ite_eq_left hlt.le, ite_eq_left hlt, atom, atom, hy, ← smul_add, smul_comm a,
        ← blend_eq]
    exact S.smul_mem _ (two_columns h (hc _) (hc _))
  · obtain rfl := e.injective heq
    rw [half, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), add_zero, atom, smul_comm a]
    exact S.smul_mem _ (h _ (hc _))
  · rw [half, ite_eq_right (not_le_of_gt hgt), ite_eq_right (not_lt_of_ge hgt.le),
        add_zero, smul_zero]
    exact S.zero_mem

omit [DecidableEq ι] in
theorem full_sum (e : ι ↪ ℕ) (M B : Tab ι) :
    ∑ i, ∑ j, half e M B i j = M * B * Mᵀ := by
  have hs : ∑ i, ∑ j, half e M B i j = ∑ i, ∑ j, atom M B i j := by
    simp only [half, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if e i < e j then atom M B j i else 0),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt (e i) (e j) with h|h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero]
    · rw [ite_eq_right (not_le_of_gt h), ite_eq_left h, zero_add]
  rw [hs]
  ext k l
  simp only [atom,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Matrix.col_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] in
theorem regroup (M B : Tab ι) (hb : Bᵀ = B) {a : ℤ}
    {L : Submodule ℤ (ι → ℤ)} {S : Submodule ℤ (Tab ι)}
    (h : accepts L S a) (hc : ∀ i, a • M.col i ∈ L) :
    a • (M * B * Mᵀ) ∈ S := by
  let e := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  rw [←full_sum e, Finset.smul_sum]
  refine S.sum_mem fun i _ => ?_
  rw [Finset.smul_sum]
  exact S.sum_mem fun j _ => half_mem e M B hb h hc i j

end
end IntegralSheets
