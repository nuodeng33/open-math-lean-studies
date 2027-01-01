module

public import LogRank.SlalomRun

/-! Reading a pure right word through one fresh letter. -/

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

def read (T : Matrix (H × L) (H × L) ℝ) (J : Matrix H H ℝ) (k : ℕ)
    (y : H → ℝ) (x : L → ℝ) : H × Word L k → ℝ :=
  run T J k *ᵥ pair y (mono x k)

theorem read_zero (y : H → ℝ) (x : L → ℝ) (i : H) (l : Word L 0) :
    read T J 0 y x (i,l) = (J *ᵥ y) i := by
  simp [read, run, mulVec, dotProduct, Fintype.sum_prod_type, pair, mono]

omit [Fintype L] in
theorem mono_cons (x : L → ℝ) (a : L) (l : Word L k) :
    mono x (k+1) (Match.cons a l) = x a * mono x k l := by
  simp [mono, Fin.prod_univ_succ]

private theorem sum_turn (F : H → L → Word L k → H → ℝ) :
    (∑ i, ∑ j, ∑ l, ∑ s, F i j l s) = ∑ s, ∑ j, ∑ i, ∑ l, F i j l s := by
  simp_rw [sum_comm (s := @univ (Word L k) _) (t := @univ H _)]
  simp_rw [sum_comm (s := @univ L _) (t := @univ H _)]
  rw [sum_comm]


theorem read_succ (y : H → ℝ) (x : L → ℝ) (i : H) (a : L) (l : Word L k) :
    read T J (k+1) y x (i,Match.cons a l) =
      (T *ᵥ pair (fun j => read T J k y x (j,l)) x) (i,a) := by
  simp only [read, mulVec, dotProduct, Fintype.sum_prod_type, Match.sum_cons (g := k),
    run_step, pair, mono_cons, sectionOf, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_turn]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sum_letter (F : H × Word L (k+1) → ℝ) :
    ∑ z, F z = ∑ l : Word L k, ∑ u : H × L, F (u.1, Match.cons u.2 l) := by
  rw [Fintype.sum_prod_type]
  simp only [Match.sum_cons (g := k), Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end LogRank.Slalom
