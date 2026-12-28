module

public import LogRank.JetDisjoint
public import LogRank.DetectorDescent

/-! A two-piece split with an arbitrary auxiliary index, and its change of matrix coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {I L : Type}

def spread [Fintype Z] (p : Matrix (Key Z d) I ℝ) :
    Matrix (Key Z d) (Key Z d × I) ℝ :=
  Matrix.of fun a u => (cut Z d * p) (u.1,a) u.2

def spun (M : Matrix L (Key Z d × I) ℝ) :
    Matrix (Key Z d) (L × I) ℝ :=
  Matrix.of fun w u => M u.1 (w,u.2)

theorem spread_apply [Fintype Z] (p : Matrix (Key Z d) I ℝ)
    (a b : Key Z d) (i : I) :
    spread p a (b,i) = (cut Z d * p) (b,a) i := rfl

theorem spun_apply (M : Matrix L (Key Z d × I) ℝ)
    (w : Key Z d) (a : L) (i : I) :
    spun M w (a,i) = M a (w,i) := rfl

theorem spread_mass [Fintype Z] [Fintype I] (p : Matrix (Key Z d) I ℝ) :
    Angle.mass (spread p) ≤ (4:ℝ)^d * Angle.mass p := by
  have hh (i : I) := cut_bound (p.col i)
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [← Finset.mul_sum] at ht
  rw [← Angle.mass_trans,← Angle.mass_trans p,Angle.mass_sum,Angle.mass_sum,
    Fintype.sum_prod_type]
  rw [sum_comm]
  simpa only [test,dotProduct,Fintype.sum_prod_type,mulVec,sq,col_apply,transpose_apply,
    spread_apply,Matrix.mul_apply] using ht

theorem spun_mass [Fintype Z] [Fintype I] [Fintype L] (M : Matrix L (Key Z d × I) ℝ) :
    Angle.mass (spun M) = Angle.mass M := by
  simp only [Angle.mass_sum,Fintype.sum_prod_type,spun_apply]
  rw [sum_comm]

end LogRank.Jet
