module

public import TensorFrontiers.TR10.Cubic.Upper.Data

/-! A rational moment-curve realization of the three marked bases. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

def curve (t : ℂ) : Vec := ![1,t,t^2]

def lag (a b c : ℂ) : Vec :=
  ((a-b)*(a-c))⁻¹ • (![b*c,-(b+c),1] : Vec)

theorem curve_det (a b c : ℂ) :
    vol (curve a) (curve b) (curve c) = (b-a)*(c-a)*(c-b) := by
  simp [curve, vol]
  ring

theorem lag_eval (a b c t : ℂ) :
    eval (lag a b c) (curve t) = ((a-b)*(a-c))⁻¹ * ((t-b)*(t-c)) := by
  simp [lag, curve, eval, Fin.sum_univ_three]
  ring

def marks (x : ℂ) : Fin 3 → ℂ := ![x,x+1,x+2]

def bases (x : ℂ) : Fin 3 → Vec :=
  ![lag x (x+1) (x+2), lag (x+1) x (x+2), lag (x+2) x (x+1)]

theorem marked_dual (x : ℂ) (i j : Fin 3) :
    eval (bases x i) (curve (marks x j)) = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [bases, marks, lag_eval]

theorem vol_scale (a b c : ℂ) (x y z : Vec) :
    vol (a • x) (b • y) (c • z) = a*b*c * vol x y z := by
  simp [vol]
  ring

/-- The three readouts use parameters 0,1,2 versus the same parameters 10 and 20. -/
theorem chosen_det (i : Fin 3) : vol (bases 0 i) (bases 10 0) (bases 20 0) ≠ 0 := by
  fin_cases i <;> norm_num [bases,lag,vol_scale,vol]

variable {α κ γ : Type} [Fintype α] [Fintype κ] [Fintype γ]

theorem Data.three_entries (D : Data α κ γ) {a b d : γ} (hab : a ≠ b) (hbd : b ≠ d)
    (ha : ∀ i, D.duals (D.corners a i) = bases 0 i)
    (hb : D.duals (D.corners b 0) = bases 10 0)
    (hd : D.duals (D.corners d 0) = bases 20 0)
    (hs : edgeCup D.tag D.faces (D.f a) (D.f b) (D.f d) ≠ 0) (i : Fin 3) :
    D.H (D.corners a i) (D.corners b 0) (D.corners d 0) ≠ 0 := by
  apply D.nonzero (D.triples.tagged a i) (D.triples.tagged b 0)
    (D.triples.tagged d 0) hab hbd _ hs
  rw [ha,hb,hd]
  exact chosen_det i

end TensorFrontiers.TR10.Cubic.Upper
