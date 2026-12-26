module

public import TensorFrontiers.TR19.Small.Linear
public import TensorFrontiers.TR19.Five.Obstruction

/-! The vanishing Pfaffian column gives an explicit isotropic hyperplane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small

open Five

theorem wedge_factor {A : M} (h : kernel A = 0) (i j : Fin 5) :
    skew A i j • skew A = Matrix.vecMulVec (skew A i) (skew A j) -
      Matrix.vecMulVec (skew A j) (skew A i) := by
  ext k l
  simp only [Matrix.smul_apply, smul_eq_mul,Matrix.sub_apply,Matrix.vecMulVec_apply]
  have hp := pf_zero h i j k l
  unfold pf at hp
  linarith only [hp]

theorem wedge_plane {A : M} (h : kernel A = 0) :
    ∃ u : Vec 5, ‖u‖ = 1 ∧ ∀ x y : Vec 5, ⟪x,u⟫ = 0 → ⟪y,u⟫ = 0 →
      x.ofLp ⬝ᵥ (skew A *ᵥ y.ofLp) = 0 := by
  by_cases hz : skew A = 0
  · refine ⟨standard 5 0,(standard 5).orthonormal.1 0,?_⟩
    simp [hz]
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin 5, skew A i j ≠ 0 := by
    by_contra! h₁
    exact hz (Matrix.ext h₁)
  let v : Vec 5 := WithLp.toLp 2 (skew A i)
  have hv : v ≠ 0 := by
    intro he
    exact hij (congrArg (fun z : Vec 5 => z j) he)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he (x : Vec 5) (hx : ⟪x,u⟫ = 0) : x.ofLp ⬝ᵥ skew A i = 0 := by
    unfold u at hx
    rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hx
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv))
  refine ⟨u,hu,fun x y hx hy => ?_⟩
  apply mul_left_cancel₀ hij
  rw [mul_zero, Matrix.dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct,
    ← Matrix.vecMul_smul, wedge_factor h i j, Matrix.vecMul_sub,
    Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,he x hx,zero_smul,zero_sub,neg_dotProduct,
    smul_dotProduct,dotProduct_comm (skew A i),he y hy,smul_zero,neg_zero]

theorem pair_five {c : ℕ} {A B : Matrix (Fin 5) (Fin c) ℝ}
    (h : PencilBound (lin A) (lin B)) (hp : kernel (A * Bᵀ) = 0) :
    matSq A + matSq B ≤ (c : ℝ) + 2 := by
  obtain ⟨u,hu,hs⟩ := wedge_plane hp
  have he : Isotropic (lin A) (lin B) u := by
    intro x y hx hy
    apply sub_eq_zero.mp
    rw [← cross_pair]
    have ha : cross A B = skew (A * Bᵀ) := by simp [cross,skew]
    rw [ha]
    exact hs x y hx hy
  obtain ⟨d,hd⟩ := basis_at (finrank_vec 5) 0 hu
  rw [matrix_energy A d,matrix_energy B d]
  exact pencil_hyperplane h hu he d hd

end TensorFrontiers.TR19.Small
