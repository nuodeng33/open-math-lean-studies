module

public import LogRank.JetKey

/-! Concatenation with truncation and the sum over all two-color masks of a word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open scoped Classical in
def merge (Z : Type) (d : ℕ) : Matrix (Key Z d) (Key Z d × Key Z d) ℝ :=
  Matrix.of fun w p => if w.val = p.1.val ++ p.2.val then 1 else 0

def splitSum : List Z → (List Z → List Z → ℝ) → ℝ
  | [], f => f [] []
  | z :: zs, f =>
      splitSum zs (fun a b => f (z :: a) b) + splitSum zs (fun a b => f a (z :: b))

open scoped Classical in
def hits (u v a b : List Z) : ℝ := if a = u ∧ b = v then 1 else 0

def cut (Z : Type) (d : ℕ) : Matrix (Key Z d × Key Z d) (Key Z d) ℝ :=
  Matrix.of fun p w => splitSum w.val (hits p.1.val p.2.val)

def concat [Fintype Z] (a b : Key Z d → ℝ) := merge Z d *ᵥ tens a b

def mix [Fintype Z] (a b : Key Z d → ℝ) := (cut Z d)ᵀ *ᵥ tens a b

theorem merge_one (w u v : Key Z d) (h : w.val = u.val ++ v.val) :
    merge Z d w (u,v) = 1 := by
  classical
  simp [merge,h]

theorem merge_zero (w u v : Key Z d) (h : w.val ≠ u.val ++ v.val) :
    merge Z d w (u,v) = 0 := by
  classical
  simp [merge,h]

theorem merge_nonneg (w : Key Z d) (p : Key Z d × Key Z d) :
    0 ≤ merge Z d w p := by
  classical
  simp only [merge,of_apply]
  split <;> norm_num

theorem cut_entry (w u v : Key Z d) :
    cut Z d (u,v) w = splitSum w.val (hits u.val v.val) := rfl

end LogRank.Jet
