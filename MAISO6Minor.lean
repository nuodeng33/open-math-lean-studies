module

public import MAISO6Core

@[expose] public section

/-! Single fixed flag of minors. No choice of a maximizer or measurable
cofactor field occurs inside an integral. -/
namespace MAIS.O6
noncomputable section
variable {p n : ℕ}
abbrev Rows (n p : ℕ) := Fin n → Feature p
abbrev Cols (n p : ℕ) := Fin n → Cell p

def tile (r : Rows n p) (c : Cols n p) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => r i (c j)
def minor (r : Rows n p) (c : Cols n p) : ℝ := (tile r c).det

theorem minor_cont (c : Cols n p) : Continuous (fun r => minor r c) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [tile,Matrix.of_apply]
  fun_prop

theorem rows_inj {r : Rows n p} {c : Cols n p} (h : minor r c ≠ 0) :
    Function.Injective r := by
  intro i j hij
  by_contra hn
  exact h (Matrix.det_zero_of_row_eq hn (funext fun k => by simp [tile,hij]))

theorem cols_inj {r : Rows n p} {c : Cols n p} (h : minor r c ≠ 0) :
    Function.Injective c := by
  intro i j hij
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn fun k => by simp [tile,hij])

theorem minor_step_axis (r : Rows n p) (c : Cols n p) (x : Feature p) (a : Cell p)
    (h : ∀ i, r i a = 0) :
    minor (Fin.cons x r) (Fin.cons a c) = x a * minor r c := by
  unfold minor
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have ht : (tile (Fin.cons x r) (Fin.cons a c)).submatrix Fin.succ Fin.succ = tile r c := by
    ext i j
    simp [tile]
  simp [tile,h]
  exact Or.inl (congrArg Matrix.det ht)

def cof (r : Rows n p) (b : Cols (n+1) p) (j : Fin (n+1)) :=
  (-1 : ℝ)^j.val * minor r (fun i => b (j.succAbove i))
def normal (r : Rows n p) (b : Cols (n+1) p) : Feature p :=
  fun a => ∑ j, if b j = a then cof r b j else 0

theorem normal_eq (r : Rows n p) (b : Cols (n+1) p) (x : Feature p) :
    pairing (normal r b) x = minor (Fin.cons x r) b := by
  unfold pairing normal
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm,minor,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (tile (Fin.cons x r) b).submatrix Fin.succ j.succAbove =
      tile r (fun i => b (j.succAbove i)) := by
    ext i k
    simp [tile]
  rw [ht]
  simp only [cof,minor,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [tile,Matrix.of_apply,Fin.cons_zero]
  ring

theorem normal_perp (r : Rows n p) (b : Cols (n+1) p) : Perp r (normal r b) := by
  intro i
  rw [normal_eq]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
  ext j
  simp [tile]

theorem normal_large (r : Rows n p) (c : Cols n p) {a : Cell p} (h : a ∉ Set.range c) :
    |minor r c| ≤ ‖normal r (Fin.cons a c)‖ := by
  have he : normal r (Fin.cons a c) a = minor r c := by
    have hn (i : Fin n) : c i ≠ a := fun hi => h ⟨i,hi⟩
    simp [normal,Fin.sum_univ_succ,cof,hn]
  rw [←he,←Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

#print axioms normal_eq
#print axioms normal_perp
#print axioms normal_large
end
end MAIS.O6
