module

public import LogRank.AdaptiveGap

/-! The real rank of a function under all independent one-bit
substitutions. A coordinate difference has at most half the rank.
No assumptions on its sign or on the Fourier support are required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Orbit

open Finset Matrix Module
variable {n d k : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Local (n : ℕ) := Fin n → Bool → Bool

def orbit (f : Cube n → ℝ) : Matrix (Local n) (Cube n) ℝ :=
  Matrix.of fun a z => f fun i => a i (z i)

def piece (f : Cube (n+1) → ℝ) (b : Bool) (z : Cube n) := f (Fin.cons b z)
def delta (f : Cube (n+1) → ℝ) := piece f true - piece f false

theorem cons_eval (f : Cube (n+1) → ℝ) (h : Bool → Bool) (a : Local n)
    (b : Bool) (z : Cube n) :
    orbit f (Fin.cons h a) (Fin.cons b z) = orbit (piece f (h b)) a z := by
  change f _ = f _
  apply congrArg f
  funext i
  cases i using Fin.cases <;> simp

theorem piece_rank (f : Cube (n+1) → ℝ) (b : Bool) :
    (orbit (piece f b)).rank ≤ (orbit f).rank := by
  have he : orbit (piece f b) = (orbit f).submatrix
      (fun a => Fin.cons (fun _ => b) a) (fun z => Fin.cons false z) := by
    ext i j
    exact (cons_eval f (fun _ => b) i false j).symm
  rw [he]
  exact rank_submatrix_le _ _ _

def difference (f : Cube (n+1) → ℝ) : Matrix (Bool × Local n) (Cube (n+1)) ℝ :=
  Matrix.of fun a z => orbit f (Fin.cons (fun b => decide (b=a.1)) a.2) z -
    orbit f (Fin.cons (fun _ => false) a.2) z

theorem difference_rank (f : Cube (n+1) → ℝ) :
    (difference f).rank ≤ (orbit f).rank := by
  rw [← finrank_span_range_row,← finrank_span_range_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b,a⟩,rfl⟩
  have he : (difference f).row (b,a) =
      (orbit f).row (Fin.cons (fun c => decide (c=b)) a) -
      (orbit f).row (Fin.cons (fun _ => false) a) := rfl
  rw [he]
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
    (Submodule.subset_span (Set.mem_range_self _))

theorem difference_eval (f : Cube (n+1) → ℝ) (a : Local n) (z : Cube n) (b c : Bool) :
    difference f (b,a) (Fin.cons c z) = if c=b then orbit (delta f) a z else 0 := by
  unfold difference
  cases b <;> cases c <;> simp only [Matrix.of_apply,cons_eval] <;> simp [delta,orbit]

theorem delta_rank (f : Cube (n+1) → ℝ) : 2*(orbit (delta f)).rank ≤ (orbit f).rank := by
  let r (b : Bool) (a : Local n) := (b,a)
  let c (b : Bool) (z : Cube n) : Cube (n+1) := Fin.cons b z
  have he b : (difference f).submatrix (r b) (c b) = orbit (delta f) := by
    ext i j
    exact (difference_eval _ _ _ _ _).trans (ite_eq_left rfl)
  have hz : (difference f).submatrix (r false) (c true) = 0 := by
    ext i j
    exact (difference_eval f i j false true).trans (ite_eq_right (by decide))
  have hh := rank_cross (difference f) (r false) (c true)
  rw [hz,rank_zero,Nat.add_zero (difference f).rank] at hh
  have hl := rank_submatrix_le ((difference f).submatrix (r false) id) id (c false)
  have hr := rank_submatrix_le ((difference f).submatrix id (c true)) (r true) id
  change ((difference f).submatrix (r false) (c false)).rank ≤ _ at hl
  change ((difference f).submatrix (r true) (c true)).rank ≤ _ at hr
  rw [he] at hl hr
  rw [two_mul]
  exact (Nat.add_le_add hl hr).trans (hh.trans (difference_rank f))

end LogRank.Orbit
