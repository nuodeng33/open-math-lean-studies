module

public import StructureCompetition.MomentComparison.TracePair

/-! Spectral decompositions, with no restriction on multiplicity or dimension. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

def action (x : E) : Sym E →ₗ[ℝ] E where
  toFun Q := (Q : Op E) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma action_apply (Q : Sym E) (x : E) : action x Q = (Q : Op E) x := rfl

lemma action_atom (x y : E) : action x (atom y) = ⟪y,x⟫ • y := outer_apply _ _

def axis (Z : Sym E) : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  (Sym.self Z).isSymmetric.eigenvectorBasis rfl

def value (Z : Sym E) : Fin (finrank ℝ E) → ℝ :=
  (Sym.self Z).isSymmetric.eigenvalues rfl

lemma axis_apply (Z : Sym E) (i : Fin (finrank ℝ E)) :
    (Z : Op E) (axis Z i) = value Z i • axis Z i := by
  have h := (Sym.self Z).isSymmetric.apply_eigenvectorBasis (n := finrank ℝ E) rfl i
  change ((Z : Op E) : E →ₗ[ℝ] E) (axis Z i) = value Z i • axis Z i
  unfold value axis
  rw [h]
  simp

lemma axis_quad (Z : Sym E) (i : Fin (finrank ℝ E)) :
    quad Z (axis Z i) = value Z i := by
  rw [quad,axis_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,(axis Z).norm_eq_one]
  ring

variable {ι : Type*} [Fintype ι]

def diagonal (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ) : Sym E := ∑ i, a i • atom (e i)

lemma diagonal_apply (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) :
    (diagonal e a : Op E) x = ∑ i, a i • ⟪e i,x⟫ • e i := by
  rw [← action_apply,diagonal,map_sum]
  simp only [map_smul,action_atom]

lemma diagonal_axis (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (i : ι) :
    (diagonal e a : Op E) (e i) = a i • e i := by
  classical
  rw [diagonal_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [e.inner_eq_ite,h]
  · simp

lemma diagonal_quad (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (x : E) :
    quad (diagonal e a) x = ∑ i, a i * ⟪e i,x⟫^2 := by
  rw [quad,diagonal_apply,sum_inner]
  simp only [real_inner_smul_left,sq]

lemma diagonal_norm {e : OrthonormalBasis ι ℝ E} {a : ι → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, |a i| ≤ b) : ‖(diagonal e a : Op E)‖ ≤ b := by
  apply op_le (Sym.self _) hb
  intro x
  rw [diagonal_quad,← e.sum_sq_norm_inner_right x,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ⟪e i,x⟫),Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem spectral (Z : Sym E) : diagonal (axis Z) (value Z) = Z := by
  apply Subtype.ext
  ext x
  rw [diagonal_apply]
  conv_rhs => rw [← (axis Z).sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,axis_apply,OrthonormalBasis.repr_apply_apply,smul_comm]

theorem observe_spectral (Q : Op E) (Z : Sym E) :
    observe Q Z = ∑ i, value Z i * quad Q (axis Z i) := by
  conv_lhs => rw [← spectral Z]
  simp only [diagonal,map_sum,map_smul,observe_atom,smul_eq_mul]

theorem tr_spectral (Z : Sym E) : tr Z = ∑ i, value Z i := by
  conv_lhs => rw [← spectral Z]
  simp [diagonal,(axis Z).norm_eq_one]

def PSD (Z : Sym E) := ∀ x : E, 0 ≤ quad (Z : Op E) x

lemma PSD.atom (x : E) : PSD (atom x) := by
  intro y
  rw [atom_val,quad_outer]
  exact sq_nonneg _

lemma PSD.iff {Z : Sym E} : PSD Z ↔ ∀ i, 0 ≤ value Z i := by
  refine ⟨fun h i => (h _).trans_eq (axis_quad Z i),?_⟩
  intro h x
  rw [← spectral Z,diagonal_quad]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h _) (sq_nonneg _)

lemma PSD.trace {Z : Sym E} (hz : PSD Z) : 0 ≤ tr Z := by
  rw [tr_spectral]
  exact Finset.sum_nonneg fun i _ => PSD.iff.mp hz i

theorem PSD.lower {Q : Op E} {Z : Sym E} (hz : PSD Z) {c : ℝ}
    (h : ∀ x, c * ‖x‖^2 ≤ quad Q x) : c * tr Z ≤ observe Q Z := by
  rw [tr_spectral,observe_spectral,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (by simpa [(axis Z).norm_eq_one] using h (axis Z i))
    (PSD.iff.mp hz i)

end

end StructureCompetition.MomentComparison
