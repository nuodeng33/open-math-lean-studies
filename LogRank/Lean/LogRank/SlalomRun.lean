module

public import LogRank.SlalomCore

/-! Iterate the two-register test with a single shared left register. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

abbrev Word (L : Type) (k : ℕ) := Fin k → L

/-- Each transition reads one new right input letter. -/
def run (T : Matrix (H × L) (H × L) ℝ) (J : Matrix H H ℝ) :
    (k : ℕ) → Matrix (H × Word L k) (H × Word L k) ℝ
  | 0 => Matrix.of fun x y => J x.1 y.1
  | k+1 => Matrix.of fun x y => ∑ i, T (x.1,x.2 0) (i,y.2 0) *
      run T J k (i,Match.tail x.2) (y.1,Match.tail y.2)

omit [Fintype L] in
theorem run_step (i j : H) (a b : L) (l s : Word L k) :
    run T J (k+1) (i,Match.cons a l) (j,Match.cons b s) =
      sectionOf T (fun h => run T J k (h,l) (j,s)) (i,a) b := by
  simp only [run, Matrix.of_apply, Match.cons_zero, Match.tail_cons, sectionOf]

theorem run_mass_succ (h : Toll T β) (J : Matrix H H ℝ) (k : ℕ) :
    Angle.mass (run T J (k+1)) ≤ β * Angle.mass (run T J k) := by
  have hs (j : H) (s : Word L k) :
      (∑ b : L, ∑ x, (run T J (k+1) x (j,Match.cons b s))^2) ≤
       β * ∑ x, (run T J k x (j,s))^2 := by
    simp only [Fintype.sum_prod_type_right, Match.sum_cons]
    simp_rw [sum_comm (s := @univ L _) (t := @univ (Word L k) _)]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro l _
    have ht := h (fun i => run T J k (i,l) (j,s))
    rw [Angle.mass_sum, en_sum, Fintype.sum_prod_type] at ht
    simp only [run_step]
    rw [sum_comm]
    simp_rw [sum_comm (s := @univ L _) (t := @univ H _)]
    exact ht
  rw [← Angle.mass_trans, Angle.mass_sum, ← Angle.mass_trans (run T J k), Angle.mass_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [Match.sum_cons, sum_comm, Finset.mul_sum]
  exact sum_le_sum fun s _ => hs j s

theorem run_mass (h : Toll T β) (hp : 0 ≤ β)
    (hm : Angle.mass J ≤ m) (k : ℕ) :
    Angle.mass (run T J k) ≤ m * β^k := by
  induction k with
  | zero =>
    simpa [Angle.mass_sum, run, Fintype.sum_prod_type] using hm
  | succ k ih =>
    refine (run_mass_succ h J k).trans ((mul_le_mul_of_nonneg_left ih hp).trans_eq ?_)
    rw [pow_succ', mul_left_comm]

end LogRank.Slalom
