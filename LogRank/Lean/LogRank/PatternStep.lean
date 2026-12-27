module

public import LogRank.SignedRequest

/-! An arbitrary pattern on the pairs of distinct positions. For
a nonsymmetric prescription only the strict lower triangle matters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

def tail (x : Layer (t+1)) : Layer t := fun i j => x i.succ j.succ

def pattern : {m : ℕ} → Layer m → Layer m → ℝ
  | 0,_,_ => 1
  | m+1,b,x => pattern (tail b) (tail x) *
      ∏ i : Fin m, eqBit (agree x i.succ 0) (b i.succ 0)

theorem pattern_nn (b x : Layer m) : 0 ≤ pattern b x := by
  induction m with
  | zero => rw [pattern]; exact zero_le_one
  | succ m ih =>
    rw [pattern]
    exact mul_nonneg (ih _ _) (prod_nonneg fun _ _ => eqBit_nn _ _)

theorem pattern_full (b x : Layer m) (h : ∀ i j, i ≠ j → agree x i j = b i j) :
    pattern b x = 1 := by
  induction m with
  | zero => rw [pattern]
  | succ m ih =>
    have he (i j : Fin m) (hh : i ≠ j) : agree (tail x) i j = tail b i j :=
      h i.succ j.succ (fun hp => hh (Fin.succ_injective _ hp))
    have hx (i : Fin m) : eqBit (agree x i.succ 0) (b i.succ 0) = 1 :=
      ite_eq_left (h _ _ (Fin.succ_ne_zero _))
    rw [pattern,ih _ _ he,prod_eq_one (fun i _ => hx i),one_mul]

def paired (r : Rows t n q) (d : Dictionary t n q) : Sample t n q :=
  fun i => (r i,d i)

def ask (v : Vertex n q) (a : Rows t n q) (b : Layer (t+1)) (i : Fin t) :=
  if b i.succ 0 then answer v.1 v.2 (a i) else !(answer v.1 v.2 (a i))

theorem ask_eq (p x b : Bool) :
    eqBit (decide (p=x)) b = eqBit p (if b then x else !x) := by
  cases p <;> cases x <;> cases b <;> rfl

theorem pattern_step (b : Layer (t+1)) (a : Rows t n q) (d : Dictionary t n q)
    (v : Vertex n q) :
    pattern b (directed (Fin.cons v (paired a d))) =
      pattern (tail b) (directed (paired a d)) * request a d v.1 (ask v a b) := by
  have he : tail (directed (Fin.cons v (paired a d))) = directed (paired a d) := by
    funext i j
    simp only [tail,directed,Fin.cons_succ]
  rw [pattern,he]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i _
  simp only [agree,directed,Fin.cons_succ,Fin.cons_zero,paired,ask,ask_eq]

theorem old_graph (a : Rows t n q) (d : Dictionary t n q) (y : Label n q)
    (z : Refresh t n) :
    directed (paired a (change (spent a a y) y d z)) = directed (paired a d) := by
  funext i j
  have he (k : Leaf n) : change (spent a a y) y d z i k (a j k) = d i k (a j k) :=
    ite_eq_right (fun h => h.1 (from_row a a y k j h.2))
  simp only [directed,paired,answer,he]
  rfl

end LogRank.FourTree
