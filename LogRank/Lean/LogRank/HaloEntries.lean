module

public import LogRank.HaloFusion

/-! All entries, including the diagonal price and cross terms, have closed forms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

theorem sum_entries (E O : Matrix X X ℝ) (d : ℕ) (i j : X) :
    (shells E O d).1 i j + (shells E O d).2 i j = (E i j + O i j)^d := by
  induction d with
  | zero => simp [shells, full]
  | succ d ih =>
      simp only [shells, both, split, Matrix.add_apply, hadamard_apply]
      rw [pow_succ, ← ih]
      ring

theorem diff_entries (E O : Matrix X X ℝ) (d : ℕ) (i j : X) :
    (shells E O d).1 i j - (shells E O d).2 i j = (E i j - O i j)^d := by
  induction d with
  | zero => simp [shells, full]
  | succ d ih =>
      simp only [shells, both, split, Matrix.add_apply, hadamard_apply]
      rw [pow_succ, ← ih]
      ring

theorem defects (f : X → Y → Bool) (E O : Matrix X X ℝ) (d : ℕ) (y : Y) (i j : X) :
    ((shells E O d).1 - signChange f y (shells E O d).2) i j =
      ((E - signChange f y O) i j)^d := by
  induction d with
  | zero => simp [shells, full, signChange]
  | succ d ih =>
      simp only [shells, exact_product, hadamard_apply]
      rw [pow_succ, ih]

def evenMass (s t : ℝ) (d : ℕ) : ℝ := ((s+t)^d + (s-t)^d) / 2
def oddMass (s t : ℝ) (d : ℕ) : ℝ := ((s+t)^d - (s-t)^d) / 2

theorem diagonals (hE : ∀ i, E i i = a) (hO : ∀ i, O i i = b) (d : ℕ) (i : X) :
    (shells E O d).1 i i = evenMass a b d ∧ (shells E O d).2 i i = oddMass a b d := by
  have hp := sum_entries E O d i i
  have hq := diff_entries E O d i i
  rw [hE, hO] at hp hq
  unfold evenMass oddMass
  constructor <;> linarith

theorem odd_pos (hb : 0 < b) (ha : b ≤ a) (hd : 0 < d) : 0 < oddMass a b d := by
  apply half_pos
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr ha) hd.ne')

theorem even_ge_odd (ha : b ≤ a) (d : ℕ) : oddMass a b d ≤ evenMass a b d := by
  unfold evenMass oddMass
  linarith [pow_nonneg (sub_nonneg.mpr ha) d]

theorem gap (a b : ℝ) (d : ℕ) : evenMass a b d - oddMass a b d = (a-b)^d := by
  unfold evenMass oddMass
  ring

end LogRank.Halo
