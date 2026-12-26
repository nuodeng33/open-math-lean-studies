module

public import TensorFrontiers.TR19.Rigidity.Dichotomy

/-! Two normal forms for every odd-square tensor attaining the energy bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil
open scoped RealInnerProductSpace Matrix TensorProduct Classical

namespace TensorFrontiers.TR19.Rigidity

open TensorFrontiers.TR19.Square (Family Controls weight)

variable {k p : ℕ}


abbrev Transverse (e : Vec k) := LinearMap.ker (innerₗ (Vec k) e)

variable {A : Family k p} {e : Vec k} {U : Vec p ≃ₗᵢ[ℝ] Vec p}

def field (A : Family k p) (e : Vec k) (U : Vec p ≃ₗᵢ[ℝ] Vec p) :
    Transverse e →ₗ[ℝ] Vec p →ₗ[ℝ] Vec p where
  toFun v := U.symm.toLinearEquiv.toLinearMap.comp (act (slice A v.val))
  map_add' v w := by
    ext y : 1
    simp [slice_add, act]
  map_smul' a v := by
    ext y : 1
    simp [slice_smul, act]

theorem AxisData.law (h : AxisData A e U) : FieldLaw (field A e U) := by
  intro v hv
  apply h.sharp v.val hv
  rw [real_inner_comm]
  exact v.property

theorem AxisData.unit_normal (h : AxisData A e U) (hk : 2 ≤ k) :
    ∃ f : Transverse e, ‖f‖ = 1 := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  obtain ⟨b,hb⟩ := basis_at (finrank_vec k) i h.unit
  have hj : ⟪e,b j⟫ = 0 := by rw [← hb]; exact b.orthonormal.2 (by simp [i,j])
  exact ⟨⟨b j, hj⟩,b.orthonormal.1 j⟩

theorem AxisData.split (h : AxisData A e U) (t : ℝ) (v : Transverse e) (y : Vec p) :
    act (slice A (t • e + v.val)) y = U (t • y + field A e U v y) := by
  have he : U (field A e U v y) = act (slice A v.val) y :=
    U.apply_symm_apply _
  rw [slice_add, slice_smul, map_add, map_smul, he, h.full]
  simp [act]

/-- The squared shortfall from norm multiplication, in the original matrix entries. -/
def gap (A : Family k p) (e : Vec k) (t : ℝ) (v : Transverse e) (y : Vec p) :=
  (t ^ 2 + ‖v‖ ^ 2) * ‖y‖ ^ 2 - vecSq (y.ofLp ᵥ* slice A (t • e + v.val))

theorem AxisData.gap_eq (h : AxisData A e U) (t : ℝ) (v : Transverse e) (y : Vec p) :
    gap A e t v y = loss (field A e U) v y y := by
  have he := h.law.alt v y
  rw [real_inner_comm] at he
  rw [gap, ← act_apply, sq_vec, h.split, U.norm_map, norm_add_sq_real,
    real_inner_smul_left, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, loss_diag]
  ring

def NormalForms (A : Family k p) (e : Vec k) : Prop :=
  (∃ z : Vec p, ‖z‖ = 1 ∧ ∀ t v y, gap A e t v y = ‖v‖ ^ 2 * ⟪z,y⟫ ^ 2) ∨
    ∃ L : Transverse e →ₗᵢ[ℝ] Vec p, ∀ t v y, gap A e t v y = ⟪L v,y⟫ ^ 2

theorem normal_forms (hk : 2 ≤ k) (hp : Odd p) (h : Controls A 1)
    (hw : weight A = k * (p - 1 : ℝ) + 1) :
    ∃ e : Vec k, ‖e‖ = 1 ∧ NormalForms A e := by
  obtain ⟨e,U,hU⟩ := common_axis hk hp h hw
  obtain ⟨f,hf⟩ := hU.unit_normal hk
  refine ⟨e,hU.unit,?_⟩
  rcases hU.law.classify hf with ⟨z,hz,h1⟩|⟨L,h2⟩
  · exact Or.inl ⟨z,hz,fun t v y => (hU.gap_eq t v y).trans (h1 v y)⟩
  exact Or.inr ⟨L,fun t v y => (hU.gap_eq t v y).trans (h2 v y)⟩

end TensorFrontiers.TR19.Rigidity
