module

public import TensorFrontiers.TR19.Clifford.Period

/-! Polarization converts skew norm products into the signed generator relations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Classical

namespace TensorFrontiers.TR19.Clifford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : V →ₗ[ℝ] Op E}

def SkewNorm (J : V →ₗ[ℝ] Op E) : Prop :=
  (∀ x y, ⟪J x y,y⟫ = 0) ∧ ∀ x y, ‖J x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2

theorem SkewNorm.skew (h : SkewNorm J) (x : V) (y z : E) : ⟪J x y,z⟫ = -⟪y,J x z⟫ := by
  have a := h.1 x (y + z)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h.1,h.1,
    real_inner_comm y (J x z)] at a
  linarith only [a]

theorem SkewNorm.sq (h : SkewNorm J) (x : V) : J x * J x = (-‖x‖ ^ 2) • (1 : Op E) := by
  ext y
  apply ext_inner_right ℝ
  intro z
  have a := h.2 x (y + z)
  rw [map_add,norm_add_sq_real,norm_add_sq_real,h.2,h.2] at a
  rw [mul_apply_eq_comp,h.skew,LinearMap.smul_apply,real_inner_smul_left,one_apply_eq_self]
  linarith only [a]

theorem SkewNorm.anti (h : SkewNorm J) {x y : V} (hxy : ⟪x,y⟫ = 0) : Anti (J x) (J y) := by
  have a := h.sq (x + y)
  rw [map_add,norm_add_sq_real,hxy,mul_zero,add_zero,add_mul,mul_add,mul_add,h.sq,h.sq,
    neg_add,add_smul] at a
  show J x * J y = -(J y * J x)
  exact eq_neg_of_add_eq_zero_left (by
    rw [show J x * J y + J y * J x =
        ((J x * J x + J x * J y) + (J y * J x + J y * J y)) -
        (J x * J x + J y * J y) by abel, h.sq,h.sq,a,sub_self])

theorem SkewNorm.dvd [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (h : SkewNorm J) :
    hrDim (finrank ℝ V) ∣ finrank ℝ E := by
  let s := finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let L : ℕ → Op E := fun i => if hi : i < s then J (b ⟨i,hi⟩) else 0
  have hl (i) (hi : i < s) : L i = J (b ⟨i,hi⟩) := dite_eq_left hi
  let G : System s E :=
    { J := L
      negSq := by
        intro i hi
        rw [hl i hi, h.sq, b.orthonormal.1, one_pow, neg_one_smul]
      skew := by
        intro i hi
        rw [hl i hi]
        exact h.skew _
      anti := by
        intro i j hi hj hn
        rw [hl i hi,hl j hj]
        exact h.anti (b.orthonormal.2 (by simp [hn])) }
  simpa using dimension G ⊤ (fun _ _ _ _ => Submodule.mem_top)

end TensorFrontiers.TR19.Clifford
