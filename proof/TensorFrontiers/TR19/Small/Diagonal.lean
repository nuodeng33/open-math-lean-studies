module

public import Mathlib.Data.Fin.Tuple.Sort
public import TensorFrontiers.TR19.Small.Bridge
public import StructureCompetition.BinaryMode.SingularFrame

/-! Choose a decreasing orthogonal system of slices in the first mode. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small


variable {a b c : ℕ}

theorem slice_add (A : Table a b c) (x y : Fin a → ℝ) :
    slice A (x+y) = slice A x + slice A y := by
  simp [slice,add_smul, Finset.sum_add_distrib]

def reframe (A : Table a b c) (d : OrthonormalBasis (Fin a) ℝ (Vec a)) :
    Table a b c := fun i => slice A (d i).ofLp

theorem slice_inner (A : Table a b c) (x : Vec a) (i : Fin b) (j : Fin c) :
    slice A x.ofLp i j = ⟪(WithLp.toLp 2 (fun r => A r i j) : Vec a),x⟫ := by
  simp [slice,Matrix.sum_apply, EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

theorem reframe_mass (A : Table a b c) (d : OrthonormalBasis (Fin a) ℝ (Vec a)) :
    mass (reframe A d) = mass A := by
  simp only [mass,reframe,matSq,vecSq]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun r i => ∑ j, A r i j ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r j => A r i j ^ 2)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [slice_inner]
  rw [d.sum_sq_inner_left, ← Rigidity.sq_vec]
  rfl

theorem reframe_ok {A : Table a b c} (h : Feasible A)
    (d : OrthonormalBasis (Fin a) ℝ (Vec a)) :
    Feasible (reframe A d) := by
  intro x y
  let v := d.repr.symm (WithLp.toLp 2 x)
  have hv : vecSq v.ofLp = vecSq x := by
    rw [Rigidity.sq_vec,show v = _ from rfl, LinearIsometryEquiv.norm_map,← Rigidity.sq_vec]
  have he : slice (reframe A d) x = slice A v.ofLp := by
    ext i j
    calc
      _ = ∑ l, x l * slice A (d l).ofLp i j := by
        simp [slice,reframe, Matrix.sum_apply]
      _ = _ := by
        rw [slice_inner A v, ← d.sum_inner_mul_inner]
        apply Finset.sum_congr rfl
        intro l _
        rw [slice_inner A,← d.repr_apply_apply,show v = _ from rfl,LinearIsometryEquiv.apply_symm_apply]
        exact mul_comm _ _
  rw [he,← hv]
  exact h _ _

def flat (B : Matrix (Fin b) (Fin c) ℝ) : EuclideanSpace ℝ (Fin b × Fin c) :=
  WithLp.toLp 2 (fun i => B i.1 i.2)

theorem flat_sq (B : Matrix (Fin b) (Fin c) ℝ) : ‖flat B‖^2 = matSq B := by
  simp [flat,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,Fintype.sum_prod_type,matSq,vecSq]

def images (A : Table a b c) : Vec a →ₗ[ℝ] EuclideanSpace ℝ (Fin b × Fin c) where
  toFun x := flat (slice A x.ofLp)
  map_add' := by
    intro x y
    ext i
    change (slice A (x.ofLp+y.ofLp)) _ _ = _
    rw [slice_add]
    rfl
  map_smul' := by
    intro r x
    ext i
    change (slice A (r • x.ofLp)) _ _ = _
    rw [slice_smul]
    rfl

structure Diagonal (A : Table a b c) : Prop where
  sorted : Antitone fun i => matSq (A i)
  sq : ∀ x, matSq (slice A x) = ∑ i, x i ^ 2 * matSq (A i)

theorem orthogonal_squares {A : Table a b c}
    (h : ∀ i j, i ≠ j → ⟪flat (A i), flat (A j)⟫ = 0) (x : Fin a → ℝ) :
    matSq (slice A x) = ∑ i, x i ^ 2 * matSq (A i) := by
  have he : flat (slice A x) = ∑ i, x i • flat (A i) := by
    ext j
    simp [flat,slice,Matrix.sum_apply]
  rw [← flat_sq,he,← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,flat_sq]
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,h _ _ hj.symm,mul_zero,mul_zero]
  simp

theorem diagonalize {A : Table a b c} (h : Feasible A) :
    ∃ B : Table a b c, Feasible B ∧ mass B = mass A ∧ Diagonal B := by
  obtain ⟨d,hd⟩ := orthogonal_image_basis (images A).toContinuousLinearMap (finrank_vec a)
  let e := Tuple.sortDesc fun i => matSq (reframe A d i)
  let u := d.reindex e.symm
  refine ⟨_,reframe_ok h u,reframe_mass A u,?_,?_⟩
  · simpa only [u,e,Function.comp_def,OrthonormalBasis.reindex_apply, Equiv.symm_symm,reframe] using
      Tuple.antitone_sortDesc (fun i => matSq (reframe A d i))
  apply orthogonal_squares
  intro i j hij
  simp only [reframe,u,OrthonormalBasis.reindex_apply,Equiv.symm_symm]
  exact hd _ _ (e.injective.ne hij)

end TensorFrontiers.TR19.Small
