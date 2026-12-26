module

public import TensorFrontiers.TR19.Quaternion.Bounds
public import StructureCompetition.BinaryMode.Frames

/-! Frame changes in the first mode of an odd square tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {k p : ℕ}


def slice (A : Family k p) (x : Vec k) := Square.combine A x.ofLp

theorem sq_vec (x : Vec k) : vecSq x.ofLp = ‖x‖ ^ 2 := by
  simp [vecSq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem slice_apply (A : Family k p) (x : Vec k) (i j : Fin p) :
    slice A x i j = ⟪(WithLp.toLp 2 (fun l => A l i j) : Vec k), x⟫ := by
  simp [slice, Square.combine, Matrix.sum_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]

theorem change_frame (A : Family k p) (b : OrthonormalBasis (Fin k) ℝ (Vec k)) :
    weight (fun l => slice A (b l)) = weight A := by
  simp only [weight, matSq, vecSq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l i => ∑ j, A l i j ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => A l i j ^ 2)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [slice_apply]
  rw [b.sum_sq_inner_left, ← sq_vec]
  rfl

theorem slice_add (A : Family k p) (x y : Vec k) :
    slice A (x + y) = slice A x + slice A y := by
  ext i j
  simp only [Matrix.add_apply, slice_apply, inner_add_right]

theorem slice_smul (A : Family k p) (c : ℝ) (x : Vec k) :
    slice A (c • x) = c • slice A x := by
  ext i j
  simp only [Matrix.smul_apply, slice_apply, real_inner_smul_right, smul_eq_mul]

theorem controls_frame {A : Family k p} (h : Controls A 1)
    (b : OrthonormalBasis (Fin k) ℝ (Vec k)) :
    Controls (fun l => slice A (b l)) 1 := by
  intro v hv
  let x := b.repr.symm (WithLp.toLp 2 v)
  have hx : vecSq x.ofLp = 1 := by
    rw [sq_vec, show x = b.repr.symm (WithLp.toLp 2 v) from rfl, LinearIsometryEquiv.norm_map, ← sq_vec]
    exact hv
  have he : Square.combine (fun l => slice A (b l)) v = slice A x := by
    ext i j
    rw [slice_apply, ← b.sum_inner_mul_inner]
    simp only [Square.combine, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_comm, ← b.repr_apply_apply, show x = b.repr.symm (WithLp.toLp 2 v) from rfl,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  exact h _ hx

theorem slice_floor (hp : Odd p) {A : Family k p} (h : Controls A 1)
    (he : weight A = k * (p - 1 : ℝ) + 1) (x : Vec k) (hx : ‖x‖ = 1) :
    p - 1 ≤ matSq (slice A x) := by
  cases k with
  | zero =>
    have hz : x = 0 := Subsingleton.elim _ _
    simp [hz] at hx
  | succ k =>
    obtain ⟨b, hb⟩ := basis_at (finrank_vec (k+1)) 0 hx
    let B : Family k p := fun i => slice A (b i.succ)
    have hc : Controls B 1 := by
      intro v hv
      have hh := controls_frame h b (Matrix.vecCons 0 v)
        (by simp [vecSq, Fin.sum_univ_succ]; exact hv)
      simpa only [Square.combine, Fin.sum_univ_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, zero_smul, zero_add, B] using hh
    have hh := Square.weight_le_odd hp zero_le_one B hc
    have ht := (change_frame A b).trans he
    rw [weight, Fin.sum_univ_succ, hb] at ht
    change matSq (slice A x) + weight B = _ at ht
    push_cast at ht
    linarith only [ht, hh]

end TensorFrontiers.TR19.Rigidity
