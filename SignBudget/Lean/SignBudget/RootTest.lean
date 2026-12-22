module

public import SignBudget.CyclicEval
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

set_option autoImplicit false
open Set Matrix Polynomial
noncomputable section
namespace SignBudget.Pencil

/-!
# Testing a strict ray with a single polynomial specialization

A Cauchy cutoff excludes zeros of both the Krylov determinant
and the value of the characteristic polynomial at the proposed
threshold. Sturm signs then count distinct real roots below it.
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The polynomial whose roots the specialization must avoid. -/
def testPoly (A : Matrix ι ι ℝ[X]) (e : ι → ℝ) (y : ℝ) : ℝ[X] :=
  (krylov A (C ∘ e)).det * A.charpoly.eval (X * C y)

theorem eval_testPoly (A : Matrix ι ι ℝ[X]) (e : ι → ℝ) (y s : ℝ) :
    (testPoly A e y).eval s =
    (krylov (A.map (Polynomial.eval s)) e).det *
      (A.map (Polynomial.eval s)).charpoly.eval (s*y) := by
  have hk : (krylov A (C ∘ e)).det.eval s = (krylov (A.map (Polynomial.eval s)) e).det := by
    change (Polynomial.evalRingHom s) _ = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_krylov]
    have he : ((Polynomial.evalRingHom s) ∘ (C ∘ e)) = e := by
      funext i
      exact eval_C
    rw [he]
    rfl
  have hc : (A.charpoly.eval (X*C y)).eval s =
        (A.map (Polynomial.eval s)).charpoly.eval (s*y) := by
    have hh := eval_map_apply (p := A.charpoly) (Polynomial.evalRingHom s) (X*C y)
    have hcoe : ⇑(Polynomial.evalRingHom s) = Polynomial.eval s := rfl
    rw [hcoe,eval_mul,eval_X,eval_C] at hh
    rw [← hcoe, charpoly_map]
    exact hh.symm
  rw [testPoly, eval_mul, hk, hc]

/-- An explicit specialization beyond all exceptional parameters. -/
def cutoff (A : Matrix ι ι ℝ[X]) (e : ι → ℝ) (y : ℝ) : ℝ :=
  1 + ((testPoly A e y).cauchyBound : ℝ)

theorem cutoff_pos (A : Matrix ι ι ℝ[X]) (e : ι → ℝ) (y : ℝ) :
    0 < cutoff A e y := by
  unfold cutoff
  positivity

variable {A : Matrix ι ι ℝ[X]} {e : ι → ℝ}

theorem testPoly_ne_zero (hA0 : (A.map (Polynomial.eval 0)).det ≠ 0)
    (hK0 : (krylov (A.map (Polynomial.eval 0)) e).det ≠ 0) (y : ℝ) :
    testPoly A e y ≠ 0 := by
  have h : (testPoly A e y).eval 0 ≠ 0 := by
    rw [eval_testPoly, zero_mul]
    apply mul_ne_zero hK0
    rw [Matrix.eval_charpoly]
    simpa [Matrix.det_neg] using
      (mul_ne_zero (pow_ne_zero (Fintype.card ι) (neg_ne_zero.mpr (one_ne_zero : (1:ℝ) ≠ 0))) hA0)
  exact fun hz => h (by rw [hz, eval_zero])

theorem cutoff_safe (hA0 : (A.map (Polynomial.eval 0)).det ≠ 0)
    (hK0 : (krylov (A.map (Polynomial.eval 0)) e).det ≠ 0) {y s : ℝ}
    (hs : cutoff A e y ≤ s) :
    (krylov (A.map (Polynomial.eval s)) e).det ≠ 0 ∧
    (A.map (Polynomial.eval s)).charpoly.eval (s*y) ≠ 0 := by
  have hn : (testPoly A e y).eval s ≠ 0 := by
    intro h
    have hlt := NNReal.coe_lt_coe.mpr
      (Polynomial.IsRoot.norm_lt_cauchyBound (testPoly_ne_zero hA0 hK0 y) (a := s) h)
    rw [coe_nnNorm, Real.norm_eq_abs] at hlt
    rw [cutoff] at hs
    linarith [le_abs_self s]
  rw [eval_testPoly] at hn
  exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

def sturmBelow (p : ℝ[X]) (x : ℝ) : ℤ :=
  sturmSignVariations p (derivative p)
    (fun f => SignType.sign ((-1)^f.natDegree * f.leadingCoeff)) -
    sturmSignVariations p (derivative p) (SignType.sign ∘ Polynomial.eval x)

theorem sturmBelow_pos_iff {p : ℝ[X]} {b : ℝ} (hb : p.eval b ≠ 0) :
    0 < sturmBelow p b ↔ ∃ x : ℝ, x < b ∧ p.eval x = 0 := by
  have hp : p ≠ 0 := fun h => hb (by rw [h, eval_zero])
  rw [sturmBelow, ← Polynomial.card_roots_Iio_eq_sturmSignVariations_sub hb,
      Int.natCast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, mem_Iio, Polynomial.IsRoot]
  exact exists_congr fun _ => and_comm

/-- A finite strict test by Sturm sign variations at the Cauchy cutoff. -/
def accept (A : Matrix ι ι ℝ[X]) (e : ι → ℝ) (y : ℝ) : Bool :=
  let B := cutoff A e y
  decide (0 < sturmBelow (A.map (Polynomial.eval B)).charpoly (B*y))

theorem accept_iff (hA0 : (A.map (Polynomial.eval 0)).det ≠ 0)
    (hK0 : (krylov (A.map (Polynomial.eval 0)) e).det ≠ 0) (y : ℝ) :
    accept A e y = true ↔ ∃ x : ℝ, x < cutoff A e y*y ∧
      (A.map (Polynomial.eval (cutoff A e y))).charpoly.eval x = 0 := by
  simp only [accept, decide_eq_true_eq]
  exact sturmBelow_pos_iff (cutoff_safe hA0 hK0 (y := y) le_rfl).2

end SignBudget.Pencil
