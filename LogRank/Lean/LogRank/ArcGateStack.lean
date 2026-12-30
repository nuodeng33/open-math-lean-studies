module

public import LogRank.ArcGate
public import LogRank.ArcSpace

/-! Independent output and input alphabets for a stack of shared operations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

section
variable {I K : Type} {n : ℕ} {T U : Matrix I (K × K) ℝ} {c β : ℝ}

def wideStack (T : Matrix I (K × K) ℝ) : (n : ℕ) → Matrix (Tape I n) (PairTape K n n) ℝ
  | 0 => Matrix.of fun _ _ => 1
  | n+1 => Square.link (packS K n n) T (wideStack T n)

theorem wideStack_cons (a : I) (i j : K) (x : Tape I n) (y z : Tape K n) :
    wideStack T (n+1) (Match.cons a x) (Match.cons i y,Match.cons j z) =
      T a (i,j) * wideStack T n x (y,z) := by
  rw [wideStack]
  exact link_entry (packS K n n) T (wideStack T n) (Match.cons a x) ((i,j),(y,z))

theorem wideStack_sq (R : Matrix I (I × I) ℝ) (n : ℕ) :
    wideStack R n = stack R n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wideStack,stack,ih]

variable [Fintype I] [Fintype K]

theorem wideStack_cost (hc : 0 ≤ c) (h : Cost T c) (n : ℕ) : Cost (wideStack T n) (c^n) := by
  induction n with
  | zero => rw [pow_zero,wideStack]; exact cost_base
  | succ n ih =>
    rw [wideStack,pow_succ']
    exact h.link ih hc _

private theorem next_price (hc : 0 ≤ c) (hb : 0 ≤ β) (n : ℕ) :
    2*(c^n*(c*β)+c*((4*c)^n*β)) ≤ (4*c)^(n+1)*β := by
  have hp := pow_le_pow_left₀ hc (by linarith : c ≤ 4*c) n
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hc hb)]

theorem wideStack_diff (hc : 0 ≤ c) (hb : 0 ≤ β) (ht : Cost T c) (hu : Cost U c)
    (hm : PairCost (T-U) (c*β)) (n : ℕ) :
    PairCost (wideStack T n - wideStack U n) ((4*c)^n*β) := by
  induction n with
  | zero =>
    intro x y
    rw [wideStack,wideStack,sub_self,zero_mulVec,show en (0 : Tape I 0 → ℝ) = 0 by simp [en]]
    exact mul_nonneg (by positivity) (en_nn _)
  | succ n ih =>
    intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (next_price hc hb n) (en_nn _))
    rw [wideStack,wideStack]
    exact link_error _ hu (wideStack_cost hc ht n) hc (by positivity) _
      (fun z => hm (fun i => x (Match.cons i z.1)) (fun i => y (Match.cons i z.2)))
      (fun i => ih (fun z => x (Match.cons i.1 z)) (fun z => y (Match.cons i.2 z)))

end

end LogRank.Square.Fast.Arc
