module

public import TensorFrontiers.TR19.Small.PfaffianPlane
public import TensorFrontiers.TR19.Small.Singular

/-! A cubic test for degeneracy of the alternating part of a size-six matrix.
We expand in the first row. When the cofactor column is zero, the five by
five principal block is itself a wedge and has a large enough radical. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix
namespace TensorFrontiers.TR19.FourPfaffian

abbrev Six := Matrix (Fin 6) (Fin 6) ℝ

def tail (A : Six) : Five.M := A.submatrix Fin.succ Fin.succ

def row (A : Six) : Five.V := fun i => A 0 i.succ - A i.succ 0

def pf (A : Six) : ℝ := row A ⬝ᵥ Five.kernel (tail A)

theorem pf_smul (A : Six) (r : ℝ) : pf (r • A) = r ^ 3 * pf A := by
  have ht : tail (r • A) = r • tail A := rfl
  have hr : row (r • A) = r • row A := by
    funext i
    simp [row,mul_sub]
  have hk : Five.kernel (r • tail A) = r ^ 2 • Five.kernel (tail A) :=
    congrArg WithLp.ofLp (Five.axis_smul r (tail A))
  rw [pf,hr,ht,hk,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pf]
  ring

theorem pf_neg (A : Six) : pf (-A) = -pf A := by
  have h := pf_smul A (-1)
  norm_num at h
  exact h

theorem pf_continuous : Continuous pf := by
  unfold pf row tail Five.kernel Five.pf Five.skew dotProduct
  simp only [Matrix.sub_apply,Matrix.transpose_apply,Matrix.submatrix_apply]
  fun_prop

/-- Three linear equations in a five-dimensional space have a common
nonzero solution, even after restricting to the last four coordinates. -/
private theorem common (u v w : Five.V) :
    ∃ x : Five.V, x ≠ 0 ∧ u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧ w ⬝ᵥ x = 0 := by
  let a : Fin 3 → Five.V := ![u,v,w]
  let f (z : Fin 4 → ℝ) (i : Fin 3) := (fun j : Fin 4 => a i j.succ) ⬝ᵥ z
  have hf : Continuous f := by unfold f dotProduct; fun_prop
  have hn (z) : f (-z) = -f z := by funext i; exact dotProduct_neg _ _
  obtain ⟨z,hz,he⟩ := Borsuk.four_three f hf hn
  let x : Five.V := Fin.cases 0 z
  have he' (i : Fin 3) : a i ⬝ᵥ x = 0 := by
    rw [dotProduct,Fin.sum_univ_succ]
    simpa only [x,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add] using
      (show (∑ j : Fin 4, a i j.succ * z j) = 0 from congrFun he i)
  refine ⟨x,?_,he' 0,he' 1,he' 2⟩
  intro h
  exact hz (funext fun i => congrFun h i.succ)

private theorem column_zero {B : Five.M} (hb : Five.kernel B = 0) (r : Five.V) :
    ∃ x : Five.V, x ≠ 0 ∧ r ⬝ᵥ x = 0 ∧ Five.skew B *ᵥ x = 0 := by
  by_cases h : Five.skew B = 0
  · obtain ⟨x,hx,hr,_⟩ := common r r r
    exact ⟨x,hx,hr,by rw [h,Matrix.zero_mulVec]⟩
  obtain ⟨i,j,hij⟩ : ∃ i j, Five.skew B i j ≠ 0 := by
    by_contra! hz
    exact h (Matrix.ext hz)
  obtain ⟨x,hx,hr,hi,hj⟩ := common r (Five.skew B i) (Five.skew B j)
  refine ⟨x,hx,hr,?_⟩
  have he : Five.skew B i j • (Five.skew B *ᵥ x) = 0 := by
    rw [← Matrix.smul_mulVec,Small.wedge_factor hb,Matrix.sub_mulVec,
        Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hj,hi]
    simp
  exact (smul_eq_zero.mp he).resolve_left hij

theorem singular {A : Six} (h : pf A = 0) :
    ∃ y : Fin 6 → ℝ, y ≠ 0 ∧ (A - Aᵀ) *ᵥ y = 0 := by
  have ex : ∃ x : Five.V, x ≠ 0 ∧ row A ⬝ᵥ x = 0 ∧ Five.skew (tail A) *ᵥ x = 0 := by
    by_cases hz : Five.kernel (tail A) = 0
    · exact column_zero hz (row A)
    exact ⟨Five.kernel (tail A),hz,h,Five.kernel_mul _⟩
  obtain ⟨x,hx,hr,he⟩ := ex
  let y : Fin 6 → ℝ := Fin.cases 0 x
  refine ⟨y,fun hy => hx (funext fun i => congrFun hy i.succ),?_⟩
  funext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp only [y,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
  cases i using Fin.cases with
  | zero => exact hr
  | succ i => exact congrFun he i

end TensorFrontiers.TR19.FourPfaffian
