module

public import LogRank.FastInvComplex

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} {n : ℕ} {T U : Matrix I (I × I) ℝ} {c δ : ℝ}

def stack (T : Matrix I (I × I) ℝ) : (n : ℕ) → Matrix (Tape I n) (PairTape I n n) ℝ
  | 0 => Matrix.of fun _ _ => 1
  | n+1 => link (packS I n n) T (stack T n)

theorem stack_cons (a i j : I) (x y z : Tape I n) :
    stack T (n+1) (Match.cons a x) (Match.cons i y,Match.cons j z) =
      T a (i,j) * stack T n x (y,z) := by
  rw [stack]
  exact link_entry (packS I n n) T (stack T n) (Match.cons a x) ((i,j),(y,z))

variable [Fintype I]

theorem stack_cost (hc : 0 ≤ c) (h : Cost T c) (n : ℕ) : Cost (stack T n) (c^n) := by
  induction n with
  | zero => rw [pow_zero,stack]; exact cost_base
  | succ n ih =>
    rw [stack,pow_succ']
    exact h.link ih hc _

theorem stack_diff (hc : 1 ≤ c) (hd : 0 ≤ δ) (ht : Cost T c) (hu : Cost U c)
    (h : PairCost (T-U) δ) (n : ℕ) :
    PairCost (stack T n - stack U n) ((4*c)^n * δ) := by
  have hc0 := zero_le_one.trans hc
  induction n with
  | zero =>
    intro x y
    rw [stack,stack,sub_self,zero_mulVec,show en (0 : Tape I 0 → ℝ) = 0 by simp [en]]
    exact mul_nonneg (by positivity) (en_nn _)
  | succ n ih =>
    intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (error_price δ c n hd hc0 hc) (en_nn _))
    rw [stack,stack]
    exact link_error _ hu (stack_cost hc0 ht n) hc0 (by positivity) _
      (fun z => h (fun i => x (Match.cons i z.1)) (fun i => y (Match.cons i z.2)))
      (fun i => ih (fun z => x (Match.cons i.1 z)) (fun z => y (Match.cons i.2 z)))

theorem stack_comp (P : Matrix I I ℝ) (n : ℕ) :
    stack T n * kronecker (factor P n) (factor P n) =
      stack (T * kronecker P P) n := by
  induction n with
  | zero =>
    ext x y
    rw [stack,stack,Matrix.mul_apply,Fintype.sum_unique]
    simp [factor]
  | succ n ih =>
    rw [stack,stack,← ih]
    apply link_change
    intro a b
    change factor P (n+1) (Match.cons a.1.1 a.2.1) (Match.cons b.1.1 b.2.1) *
      factor P (n+1) (Match.cons a.1.2 a.2.2) (Match.cons b.1.2 b.2.2) =
      P a.1.1 b.1.1 * P a.1.2 b.1.2 * (factor P n a.2.1 b.2.1 * factor P n a.2.2 b.2.2)
    rw [factor_cons,factor_cons,mul_mul_mul_comm]

omit [Fintype I] in
theorem applyC_kron {J K L : Type} [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix L K ℝ) (x : J → ℂ) (y : K → ℂ) :
    applyC (kronecker A B) (ct x y) = ct (applyC A x) (applyC B y) := by
  funext p
  simp only [applyC,Fintype.sum_prod_type,ct,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ((A p.1 i * B p.2 j:ℝ):ℂ) * _ = _
  rw [Complex.ofReal_mul]
  ring

theorem stack_pair (P : Matrix I I ℝ) (x : Tape I n → ℂ) :
    applyC (stack T n) (ct (applyC (factor P n) x) (applyC (factor P n) x)) =
      applyC (stack (T * kronecker P P) n) (ct x x) := by
  rw [← applyC_kron,← applyC_comp,stack_comp]

end LogRank.Square.Fast
