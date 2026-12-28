module

public import PairRows.Operations

/-! From ordinary coefficient vectors to polynomials, including a moving translation. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {α : Type*} [TopologicalSpace α] {f : α → ℝ[X]} {t : α → ℝ} {n : ℕ}
    {p : ℝ[X]}

def fromVec (n : ℕ) (v : Fin (n+1) → ℝ) := ∑ i : Fin (n+1), C (v i)*X^i.val

lemma fromVec_get (n : ℕ) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (fromVec n x).coeff i.val = x i := by
  simp only [fromVec,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]
  simp

lemma fromVec_cap (n : ℕ) (x : Fin (n+1) → ℝ) : (fromVec n x).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  simp only [fromVec,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  exact Finset.sum_eq_zero (fun i _ => by simp [show j ≠ i.val by omega])

lemma fromVec_vec (hp : p.natDegree ≤ n) : fromVec n (vec n p) = p := by
  ext j
  by_cases hj : j ≤ n
  · exact fromVec_get n _ ⟨j,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt ((fromVec_cap n _).trans_lt (by omega : n < j)),
    coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega : n < j))]

theorem cont_read (n : ℕ) : ContRows (fromVec n) :=
  ContRows.sum (F := fun i (x : Fin (n+1) → ℝ) => C (x i)*X^i.val) _
    (fun i _ => (cont_C (continuous_apply i)).mul (cont_fixed _))

lemma ContRows.comp {β : Type*} [TopologicalSpace β] {g : β → α} (hf : ContRows f)
    (hg : Continuous g) : ContRows (fun z => f (g z)) :=
  fun i => (hf i).comp hg

lemma ContRows.translate (hf : ContRows f) (hb : ∀ z, (f z).natDegree ≤ n)
    (ht : Continuous t) : ContRows (fun z => taylor (t z) (f z)) := by
  have h := (cont_fixed (α := α) X).add (cont_C ht)
  have e : (fun z => taylor (t z) (f z)) =
      fun z => ∑ i : Fin (n+1), C ((f z).coeff i.val)*(X+C (t z))^i.val := by
    funext z
    conv_lhs => arg 2;rw [←fromVec_vec (hb z)]
    simp only [fromVec,ABCCommon.vec,map_sum,taylor_mul,taylor_C,taylor_X_pow]
  rw [e]
  exact ContRows.sum (F := fun (i : Fin (n+1)) (z : α) => C ((f z).coeff i.val)*(X+C (t z))^i.val)
    _ (fun i _ => (cont_C (hf _)).mul (h.pow _))

end
end MultiplicationBudget.ABCCommon
