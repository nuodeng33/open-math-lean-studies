module

public import LogRank.FastInvForms
public import LogRank.FastInvMarked

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I : Type} [Fintype Z] {d n k h : ℕ}

def takeCol (H : Matrix (Key Z d) I ℝ) (i : I) (f : Key Z d → ℝ) (b : Key Z d) :=
  ∑ a, H a i * slice f a b

theorem take_dot (H : Matrix (Key Z d) I ℝ) (i : I) (f u : Key Z d → ℝ) :
    takeCol H i f ⬝ᵥ u = f ⬝ᵥ mix (H.col i) u := by
  rw [mix,adjoint,transpose_transpose]
  simp only [dotProduct,takeCol,sum_mul,Fintype.sum_prod_type,slice,Moment.tens]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Matrix.col_apply]; ring

theorem take_read (H : Matrix (Key Z d) I ℝ) (i : I) (f : Key Z d → ℝ) (x : Tape I n) :
    read H f (n+1) (Match.cons i x) = read H (takeCol H i f) n x := by
  simp only [read,chain_step,Match.cons_zero,Match.cons_succ,take_dot]

def extCol (H : Matrix (Key Z d) I ℝ) : Matrix (Key Z d) (Option I) ℝ :=
  Matrix.of fun a i => match i with
    | none => Jet.one Z d a
    | some j => H a j

theorem take_some (H : Matrix (Key Z d) I ℝ) (i : I) (f : Key Z d → ℝ) :
    takeCol (extCol H) (some i) f = takeCol H i f := rfl

theorem take_none (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) :
    takeCol (extCol H) none f = f := by
  funext b
  simp [takeCol,extCol,Jet.one,ite_mul,slice_empty]

def used (y : Tape (Option I) n) := ∑ j, (if y j = none then 0 else (1:ℕ))

theorem used_le (y : Tape (Option I) n) : used y ≤ n := by
  apply le_trans (sum_le_sum (g := fun _ => 1) fun _ _ => by split <;> omega)
  simp

theorem used_none (y : Tape (Option I) n) :
    used (Match.cons none y) = used y := by simp [used,Fin.sum_univ_succ]

theorem used_some (i : I) (y : Tape (Option I) n) :
    used (Match.cons (some i) y) = used y + 1 := by simp [used,Fin.sum_univ_succ,add_comm]

def liftT (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (k : ℕ)
    (y : Tape (Option I) k) :=
  r^(used y) * (k-used y).factorial * read (extCol H) f k y

theorem liftT_inv (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (k : ℕ) :
    Invariant (liftT r H f k) := by
  intro y σ
  have he : used (y ∘ σ) = used y :=
    Equiv.sum_comp σ (fun i => if y i = none then 0 else (1:ℕ))
  simp only [liftT,he,read_inv (extCol H) f k y σ]

theorem liftT_some (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (i : I)
    (y : Tape (Option I) k) :
    liftT r H f (k+1) (Match.cons (some i) y) = r * liftT r H (takeCol H i f) k y := by
  rw [liftT,used_some,take_read,take_some,liftT,pow_succ',Nat.add_sub_add_right]
  ring

theorem liftT_none (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (y : Tape (Option I) k) :
    liftT r H f (k+1) (Match.cons none y) =
      ((k-used y:ℕ)+1:ℝ) * liftT r H f k y := by
  rw [liftT,used_none,take_read,take_none,liftT,
    show k+1-used y = k-used y+1 by have := used_le y; omega,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

def cuts (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) :
    (h : ℕ) → Tape I h → Key Z d → ℝ
  | 0, _ => f
  | h+1, x => cuts H (takeCol H (x 0) f) h (Match.tail x)

theorem cuts_cons (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (i : I)
    (x : Tape I h) :
    cuts H f (h+1) (Match.cons i x) = cuts H (takeCol H i f) h x := by
  rw [cuts,Match.cons_zero,Match.tail_cons]

theorem liftT_zero (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (x : Tape (Option I) 0) : liftT r H f 0 x = f (empty Z d) := by
  simp [liftT,used,read_nil]

end LogRank.Square.Fast
