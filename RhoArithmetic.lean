module

public import ShiftedKrylov

@[expose] public section

/-! Exact rational arithmetic specialized to ρ^11=11!. Entries are
reduced modulo the relation, with evaluation transport proved in Lean. -/
open Matrix
open scoped BigOperators

namespace IE28.Rho

abbrev C := Fin 11 → ℚ

def one : C := Pi.single 0 1

def X : C := Pi.single 1 1

def add (a b : C) : C := fun i => a i + b i
def neg (a : C) : C := fun i => -a i
def sub (a b : C) : C := fun i => a i-b i
def smul (s : ℚ) (a : C) : C := fun i => s*a i

def mul (a b : C) : C := fun k =>
  ∑ i : Fin 11, ∑ j : Fin 11,
    if k.val = (i.val+j.val)%11 then a i*b j *
      (if 11 ≤ i.val+j.val then (Nat.factorial 11 : ℚ) else 1) else 0

noncomputable section

def eval (ρ : ℝ) (a : C) : ℝ := ∑ i : Fin 11, (a i : ℝ)*ρ^i.val

theorem eval_zero (ρ : ℝ) : eval ρ 0 = 0 := by simp [eval]
theorem eval_one (ρ : ℝ) : eval ρ one = 1 := by
  unfold eval one
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
theorem eval_X (ρ : ℝ) : eval ρ X = ρ := by
  unfold eval X
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
theorem eval_add (ρ : ℝ) (a b : C) : eval ρ (add a b) = eval ρ a+eval ρ b := by
  simp [eval,add,add_mul,Finset.sum_add_distrib]
theorem eval_neg (ρ : ℝ) (a : C) : eval ρ (neg a) = -eval ρ a := by
  simp [eval,neg,Finset.sum_neg_distrib]
theorem eval_sub (ρ : ℝ) (a b : C) : eval ρ (sub a b) = eval ρ a-eval ρ b := by
  simp [eval,sub,sub_mul,Finset.sum_sub_distrib]
theorem eval_smul (ρ : ℝ) (q : ℚ) (a : C) : eval ρ (smul q a) = (q : ℝ)*eval ρ a := by
  simp [eval,smul, Finset.mul_sum,mul_assoc]

theorem eval_basis_reduction (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ))
    (i j : Fin 11) :
    (if 11 ≤ i.val+j.val then (Nat.factorial 11 : ℝ) else 1)*ρ^((i.val+j.val)%11) =
      ρ^i.val*ρ^j.val := by
  rw [← pow_add]
  by_cases h : 11 ≤ i.val+j.val
  · rw [if_pos h,show (i.val+j.val)%11 = i.val+j.val-11 by
      have := i.isLt; have := j.isLt; omega,← hρ,← pow_add,Nat.add_sub_of_le h]
  · rw [if_neg h,Nat.mod_eq_of_lt (by omega),one_mul]

theorem eval_mul (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) (a b : C) :
    eval ρ (mul a b) = eval ρ a * eval ρ b := by
  simp only [eval,mul,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let k : Fin 11 := ⟨(i.val+j.val)%11,Nat.mod_lt _ (by decide)⟩
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · have hk : k.val = (i.val+j.val)%11 := rfl
    rw [if_pos hk]
    simp only [Rat.cast_mul,apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_natCast,Rat.cast_one]
    rw [mul_assoc (a i : ℝ) (b j : ℝ),mul_assoc, mul_assoc, hk,eval_basis_reduction ρ hρ]
    ring
  · intro x _ hx
    have hh : x.val ≠ (i.val+j.val)%11 := fun he => hx (Fin.ext he)
    rw [if_neg hh,Rat.cast_zero,zero_mul]

theorem eval_finsetSum {i : Type*} [Fintype i] (ρ : ℝ) (c : i → C) :
    eval ρ (∑ k, c k) = ∑ k, eval ρ (c k) := by
  simp only [eval,Finset.sum_apply,Rat.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

#print axioms IE28.Rho.eval_mul

end
end IE28.Rho
