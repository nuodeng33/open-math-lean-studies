module

public import TaperedConstruction.Upper

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

def e (n b : ℕ) := n+b+n
def D (n b : ℕ) (c : ℝ) : ℝ[X] := X^(n+b) + c • X^n
def sourceValue (n b : ℕ) (τ : ℝ) (Y : ℕ → ℝ[X]) (j : ℕ) : ℝ[X] :=
  X^(e n b) * Y j + D n b (mark τ j) * X^j
def diagonal (n b : ℕ) : ℝ[X] := ∑ j ∈ Finset.range b, (X:ℝ[X])^(n+j)

lemma D_coeff_upper (n b k : ℕ) (c : ℝ) (p : ℝ[X]) :
    (D n b c * p).coeff (n+b+k) = p.coeff k + c * p.coeff (k+b) := by
  rw [D,add_mul,smul_mul_assoc,coeff_add,AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,add_comm (n+b) k,coeff_X_pow_mul,←add_assoc,add_comm k n,add_assoc,
      coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left]

lemma D_coeff_low {n k : ℕ} (b : ℕ) (c : ℝ) (p : ℝ[X]) (h : k < n) :
    (D n b c * p).coeff k = 0 := by
  rw [D,add_mul,smul_mul_assoc,coeff_add,AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_right (by omega),
      ite_eq_right (by omega),mul_zero,add_zero]

lemma D_monomial (n b j k : ℕ) (c : ℝ) :
    (D n b c * X^j).coeff k = (if k=n+b+j then 1 else 0) + c * (if k=n+j then 1 else 0) := by
  rw [D,add_mul,smul_mul_assoc,←pow_add,←pow_add,coeff_add,
      AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_X_pow,coeff_X_pow]

lemma next_low {n b k : ℕ} (τ : ℝ) (Y : ℕ → ℝ[X]) (j : ℕ) (h : k < e n b) :
    (sourceValue n b τ Y j).coeff k = (D n b (mark τ j) * X^j).coeff k := by
  rw [sourceValue,coeff_add,coeff_X_pow_mul',ite_eq_right h.not_ge,zero_add]

lemma next_starts {n b j : ℕ} {τ : ℝ} (Y : ℕ → ℝ[X]) (hτ : 0 < τ) (hj : j < b) :
    Starts (sourceValue n b τ Y j) (n+j) := by
  constructor
  · intro k hk
    rw [next_low τ Y j (by unfold e;omega),D_monomial,
      ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,add_zero]
  · rw [next_low τ Y j (by unfold e;omega),D_monomial,
      ite_eq_right (by omega),ite_eq_left rfl,mul_one,zero_add]
    unfold mark
    positivity

variable {n b i : ℕ} {τ : ℝ} {Y : ℕ → ℝ[X]} {W : Space ℝ}

lemma difference_column (hτ : 0 < τ) (j k : ℕ) (hk : k < e n b)
    (f : ℕ → ℝ) :
    (((f (n+j)-f (n+i)) / (mark τ j - mark τ i)) •
      (sourceValue n b τ Y j - D n b (mark τ i) * X^j)).coeff k =
      (f (n+j)-f (n+i)) * (if k=n+j then 1 else 0) := by
  rw [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_sub,next_low τ Y j hk,
    D_monomial,D_monomial,add_sub_add_left_eq_sub,←sub_mul,←mul_assoc]
  by_cases hv : j=i
  · simp [hv]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (mark_ne hτ hv))]

/-- A single extra column replaces the matching-index difference. -/
theorem middle_block (hτ : 0 < τ) (hn : ∀ j < b, sourceValue n b τ Y j ∈ W)
    (he : ∀ j < b, D n b (mark τ i) * X^j ∈ W) (hc : diagonal n b ∈ W) (f : ℕ → ℝ) :
    ∃ p ∈ W, ∀ k < e n b,
      p.coeff k = if n ≤ k ∧ k < n+b then f k else 0 := by
  let q := fun j => ((f (n+j)-f (n+i)) / (mark τ j - mark τ i)) •
    (sourceValue n b τ Y j - D n b (mark τ i) * X^j)
  refine ⟨(f (n+i)) • diagonal n b + ∑ j ∈ Finset.range b, q j,
    W.add_mem (W.smul_mem _ hc) (W.sum_mem (fun j hj => W.smul_mem _
      (W.sub_mem (hn j (Finset.mem_range.mp hj)) (he j (Finset.mem_range.mp hj))))),fun k hk => ?_⟩
  rw [coeff_add,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,diagonal,
    finsetSum_coeff,finsetSum_coeff,Finset.mul_sum,←Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range b, if k=n+j then f k else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      unfold q
      rw [difference_column hτ j k hk,coeff_X_pow]
      split
      · rename_i heq
        rw [heq]
        ring
      · ring
    _ = _ := by
      split
      · rename_i h
        rw [Finset.sum_eq_single_of_mem (k-n) (Finset.mem_range.mpr (by omega))]
        · exact ite_eq_left (by omega)
        · intro j _ hj
          exact ite_eq_right (by omega)
      · apply Finset.sum_eq_zero
        intro j hj
        exact ite_eq_right (by have := Finset.mem_range.mp hj; omega)

end
end MultiplicationBudget.TaperedConstruction
