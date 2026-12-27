module

public import FixedXC.Spatial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases

/-! The three-dimensional moment curve, with arbitrary increasing parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Spatial

variable {n : ℕ}

def moment (t : ℝ) : Point 3 := WithLp.toLp 2 (fun j ↦ t^(j.val+1))

theorem moment_ordered {t : Fin n → ℝ} (ht : StrictMono t) :
    Ordered (homogenize (moment ∘ t)) 1 := by
  intro a b c d hab hbc hcd
  let e : Fin 4 → Fin n := ![a,b,c,d]
  have he : StrictMono e := by
    apply (Fin.strictMono_iff_lt_succ (n := 3)).mpr
    intro j
    fin_cases j
    · exact hab
    · exact hbc
    · exact hcd
  let v := t ∘ e
  let P := homogenize (moment ∘ t)
  have eq : mat (P a) (P b) (P c) (P d) = Matrix.vandermonde v := by
    ext i j
    have hh : mat (P a) (P b) (P c) (P d) i = P (e i) := by fin_cases i <;> rfl
    rw [hh]
    cases j using Fin.cases <;>
      simp [P, v, homogenize, moment, Matrix.vandermonde_apply]
  rw [one_mul]
  change 0 < (mat (P a) (P b) (P c) (P d)).det
  rw [eq, Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr ((ht.comp he) (Finset.mem_Ioi.mp hj))

/-- An exact extension for an arbitrary ordered sample, with no spacing condition. -/
theorem moment_bound (hn : 4 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t) :
    (extensionComplexity (convexHull ℝ (Set.range (moment ∘ t))) : ℝ) ≤
      336 * Real.sqrt n + 10 :=
  ordered_bound hn _ (moment_ordered ht)

end FixedXC.Spatial
