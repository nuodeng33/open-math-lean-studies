module

public import TensorFrontiers.TR19.FourMixed.Zero
public import TensorFrontiers.TR19.Small.Linear

/-! Two leading contractions as a bilinear map into rectangular matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourPfaffian

open Extension Pencil Reduction FourMixed

variable {p : ℕ}

abbrev Block (p : ℕ) := Matrix (Fin 6) (Fin p) ℝ

def pack (U : Tensor ![6,p]) : Block p :=
  Matrix.of fun i j => U (idx 6 ![p] (i,singleton p j))

theorem pack_sq (U : Tensor ![6,p]) : frobSq ![6,p] U = matSq (pack U) := by
  rw [frobSq_slice, matSq]
  apply Finset.sum_congr rfl
  intro i _
  rw [frobSq,← (singleton p).sum_comp]
  rfl

theorem pack_bound (hp : 0 < p) {U : Tensor ![6,p]} (h : spectral ![6,p] U ≤ 1) :
    Bound (pack U) 1 := by
  intro u
  by_cases hu : u = 0
  · simp [hu,vecSq]
  obtain ⟨r,w,_,hw,rfl⟩ := unit_scale u hu
  rw [Matrix.smul_vecMul,vecSq_smul,vecSq_smul,hw,mul_one,one_mul]
  nth_rw 2 [← mul_one (r^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := unary_bound hp _ (peel_ball ![p] (by decide) (unary_pos hp) h hw)
  rw [frobSq,← (singleton p).sum_comp] at he
  exact he

def block (T : Tensor ![3,3,6,p]) (x y : V 3) : Block p :=
  pack (peel ![6,p] (peel ![3,6,p] T x) y)

theorem block_x (T : Tensor ![3,3,6,p]) (x y : V 3) (r : ℝ) :
    block T (r • x) y = r • block T x y := by
  rw [block,peel_right,peel_left]
  rfl

theorem block_y (T : Tensor ![3,3,6,p]) (x y : V 3) (r : ℝ) :
    block T x (r • y) = r • block T x y := by
  rw [block,peel_right]
  rfl

theorem add_x (T : Tensor ![3,3,6,p]) (x u y : V 3) :
    block T (x + u) y = block T x y + block T u y := by
  have he : peel ![3,6,p] T (x + u) = peel ![3,6,p] T x + peel ![3,6,p] T u := by
    funext i
    exact add_dotProduct _ _ _
  rw [block,he]
  ext i j
  let S := peel ![3,6,p] T x
  let R := peel ![3,6,p] T u
  let I := idx 6 ![p] (i,singleton p j)
  change y ⬝ᵥ (fiber 3 ![6,p] S I + fiber 3 ![6,p] R I) = _
  exact dotProduct_add _ _ _

theorem add_y (T : Tensor ![3,3,6,p]) (x y v : V 3) :
    block T x (y + v) = block T x y + block T x v := by
  ext i j
  exact add_dotProduct y v (fiber 3 ![6,p] (peel ![3,6,p] T x) (idx 6 ![p] (i,singleton p j)))

theorem block_cont {ι : Type} [TopologicalSpace ι] (T : Tensor ![3,3,6,p])
    {x y : ι → V 3} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun u => block T (x u) (y u) := by
  have h := peel_cont ![6,p] (peel_cont ![3,6,p] (continuous_const (y := T)) hx) hy
  apply continuous_matrix
  intro i j
  exact (continuous_apply (idx 6 ![p] (i,singleton p j))).comp h

theorem unit_bound (hp : 0 < p) {T : Tensor ![3,3,6,p]} (h : spectral ![3,3,6,p] T ≤ 1)
    {x y : V 3} (hx : vecSq x = 1) (hy : vecSq y = 1) : Bound (block T x y) 1 := by
  have h₀ := prepend_pos (by decide : 0 < 6) (unary_pos hp)
  exact pack_bound hp (peel_ball ![6,p] (by decide) h₀
    (peel_ball ![3,6,p] (by decide) (prepend_pos (by decide : 0 < 3) h₀) h hx) hy)

theorem product_bound (hp : 0 < p) {T : Tensor ![3,3,6,p]} (h : spectral ![3,3,6,p] T ≤ 1)
    (x y : V 3) : Bound (block T x y) (vecSq x * vecSq y) := by
  intro z
  by_cases hx : x = 0
  · have hz : block T 0 y = 0 := by simpa using block_x T 0 y 0
    simp [hx,hz,vecSq]
  by_cases hy : y = 0
  · have hz : block T x 0 = 0 := by simpa using block_y T x 0 0
    simp [hy,hz,vecSq]
  obtain ⟨r,u,_,hu,rfl⟩ := unit_scale x hx
  obtain ⟨s,v,_,hv,rfl⟩ := unit_scale y hy
  rw [block_x,block_y,Matrix.vecMul_smul,Matrix.vecMul_smul,vecSq_smul,vecSq_smul,
    vecSq_smul,vecSq_smul,hu,hv,mul_one,mul_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using unit_bound hp h hu hv z)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end TensorFrontiers.TR19.FourPfaffian
