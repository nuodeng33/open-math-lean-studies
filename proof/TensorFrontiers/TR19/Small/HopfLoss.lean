module

public import TensorFrontiers.TR19.Small.Diagonal
public import TensorFrontiers.TR19.Hopf
public import TensorFrontiers.TR19.Small.DoubleGeneral.Zero

/-!
# Slice energy losses from the Hopf obstructions

The first r slices span the combinations supported on the first r
coordinates. A nonzero combination with one or two independent left null
vectors loses the corresponding number of copies of its squared norm bound.
The decreasing diagonal form transfers this loss to slice r - 1.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small

variable {a b c r : ℕ}

private theorem length_pos {x : Fin a → ℝ} (hx : x ≠ 0) : 0 < vecSq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private def unitDir (x : Fin b → ℝ) := (Real.sqrt (vecSq x))⁻¹ • x

private theorem unitDir_sq {x : Fin b → ℝ} (hx : x ≠ 0) : vecSq (unitDir x) = 1 := by
  have hp := length_pos hx
  rw [unitDir, vecSq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem unitDir_null {B : Matrix (Fin b) (Fin c) ℝ} {x : Fin b → ℝ}
    (hx : x ᵥ* B = 0) : unitDir x ᵥ* B = 0 := by
  rw [unitDir, Matrix.smul_vecMul, hx, smul_zero]

private theorem projection_sq (x u : Fin b → ℝ) (hu : u = 0 ∨ vecSq u = 1) :
    vecSq (x - (x ⬝ᵥ u) • u) = vecSq x - (x ⬝ᵥ u) ^ 2 := by
  rcases hu with rfl | hu
  · simp
  rw [← dot_self, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_comm u x, dot_self u, hu, dot_self x]
  simp only [smul_eq_mul]
  ring

/-- The second direction may be zero for the single-kernel case. -/
private theorem kernel_bound {B : Matrix (Fin b) (Fin c) ℝ} {t : ℝ} (h : Bound B t)
    {u v : Fin b → ℝ} (hu : vecSq u = 1) (hv : v = 0 ∨ vecSq v = 1)
    (ho : u ⬝ᵥ v = 0) (h1 : u ᵥ* B = 0) (h2 : v ᵥ* B = 0) :
    matSq B ≤ t * ((b : ℝ) - 1 - vecSq v) := by
  have row (i : Fin b) : vecSq (B i) ≤ t * (1 - u i ^ 2 - v i ^ 2) := by
    let e : Fin b → ℝ := Pi.single i 1
    let w := e - (e ⬝ᵥ u) • u
    have hw : w ᵥ* B = B i := by
      rw [show w = _ from rfl, Matrix.sub_vecMul, Matrix.smul_vecMul, h1,
        smul_zero, sub_zero, show e = _ from rfl, Matrix.single_one_vecMul]
      rfl
    have hvw : w ⬝ᵥ v = v i := by
      simp [w, e, sub_dotProduct, smul_dotProduct, ho]
    have he : vecSq e = 1 := by simp [e, ← dot_self]
    have hw' : vecSq w = 1 - u i ^ 2 := by
      rw [show w = _ from rfl, projection_sq e u (.inr hu), he]
      simp [e]
    have ht := h (w - (w ⬝ᵥ v) • v)
    rw [Matrix.sub_vecMul, hw, Matrix.smul_vecMul, h2, smul_zero, sub_zero,
      projection_sq w v hv, hw', hvw] at ht
    exact ht
  calc
    matSq B ≤ ∑ i, t * (1 - u i ^ 2 - v i ^ 2) := Finset.sum_le_sum fun i _ => row i
    _ = t * ((b : ℝ) - 1 - vecSq v) := by
      unfold vecSq at hu ⊢
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu]
      simp

private def padFirst (a : ℕ) (x : Fin r → ℝ) (i : Fin a) : ℝ :=
  if h : i.val < r then x ⟨i.val, h⟩ else 0

private theorem padFirst_ne (hr : r ≤ a) {x : Fin r → ℝ} (hx : x ≠ 0) :
    padFirst a x ≠ 0 := by
  intro he
  apply hx
  funext i
  have h := congrFun he ⟨i.val, i.isLt.trans_le hr⟩
  simpa [padFirst, i.isLt] using h

private def response (A : Table a b c) (r : ℕ) (x : Fin r → ℝ) (y : Fin b → ℝ) :=
  y ᵥ* slice A (padFirst a x)

private theorem response_cont (A : Table a b c) (r : ℕ) :
    Continuous (Function.uncurry (response A r)) := by
  apply Continuous.matrix_vecMul continuous_snd
  unfold slice
  apply continuous_finsetSum
  intro i _
  have hx : Continuous (fun p : (Fin r → ℝ) × (Fin b → ℝ) => padFirst a p.1 i) := by
    by_cases hi : i.val < r
    · simp only [padFirst, hi, dite_true]
      exact (continuous_apply _).comp continuous_fst
    simp only [padFirst, hi, dite_false]
    exact continuous_const
  exact hx.smul (continuous_const (y := A i))

private theorem response_left (A : Table a b c) (r : ℕ) :
    ∀ x y, response A r (-x) y = -response A r x y := by
  intro x y
  have he : padFirst a (-x) = -padFirst a x := by
    funext i
    by_cases hi : i.val < r <;> simp [padFirst, hi]
  simp [response, he, slice, Matrix.vecMul_neg, Finset.sum_neg_distrib]

private theorem response_right (A : Table a b c) (r : ℕ) :
    ∀ x y, response A r x (-y) = -response A r x y :=
  fun _ _ => Matrix.neg_vecMul _ _

private theorem transfer {A : Table a b c} (hd : Diagonal A) (j : Fin a)
    (hr : r = j.val + 1) {x : Fin r → ℝ} (hx : x ≠ 0) {t : ℝ}
    (h : matSq (slice A (padFirst a x)) ≤ vecSq (padFirst a x) * t) :
    matSq (A j) ≤ t := by
  have hp := length_pos (padFirst_ne (a := a) (by omega) hx)
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ h
  rw [hd.sq, vecSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ≤ j
  · exact mul_le_mul_of_nonneg_left (hd.sorted hi) (sq_nonneg _)
  simp [padFirst, show ¬i.val < r by omega]

/-- Odd binomial parity forces a loss of one in the indicated diagonal slice. -/
theorem hopf_loss {a b c : ℕ} {A : Table a b c} (h : Feasible A) (hd : Diagonal A)
    (j : Fin a) (hb : 0 < b) (hc : c = j.val + 1 + b - 2)
    (ho : Odd (c.choose (b-1))) : matSq (A j) ≤ (b : ℝ) - 1 := by
  obtain ⟨x, y, hx, hy, he⟩ := Hopf.odd_zero (Nat.succ_pos j.val) hb hc ho
    (response A _) (response_cont A _) (response_left A _) (response_right A _)
  apply transfer hd j rfl hx
  have hu : unitDir y ᵥ* slice A (padFirst a x) = 0 := unitDir_null he
  have hk := kernel_bound (h _) (unitDir_sq hy) (v := 0) (.inl rfl)
    (by simp) hu (by simp)
  simpa [vecSq] using hk

/-- In the 5 by 6 by 6 prefix two orthogonal kernel vectors occur together. -/
theorem double_loss {a : ℕ} {A : Table a 6 6} (h : Feasible A) (hd : Diagonal A)
    (j : Fin a) (hj : j.val = 4) : matSq (A j) ≤ (4 : ℝ) := by
  obtain ⟨x, y, z, hx, hy, hz, ho, he, hf⟩ := Hopf.double_zero
    (response A 5) (response_cont A 5) (response_left A 5) (response_right A 5)
  apply transfer hd j (r := 5) (by omega) hx
  have hu : unitDir y ᵥ* slice A (padFirst a x) = 0 := unitDir_null he
  have hv : unitDir z ᵥ* slice A (padFirst a x) = 0 := unitDir_null hf
  have huv : unitDir y ⬝ᵥ unitDir z = 0 := by
    rw [unitDir, unitDir, smul_dotProduct, dotProduct_smul, ho, smul_zero, smul_zero]
  have hk := kernel_bound (h _) (unitDir_sq hy) (.inr (unitDir_sq hz)) huv hu hv
  rw [unitDir_sq hz] at hk
  norm_num at hk
  exact hk

/-- The fifth diagonal slice loses two units whenever the square side
is two modulo four. The two kernel vectors occur in the same combination. -/
theorem double_loss_general {a b : ℕ} {A : Table a b b} (h : Feasible A) (hd : Diagonal A)
    (hb : b % 4 = 2) (j : Fin a) (hj : j.val = 4) : matSq (A j) ≤ (b : ℝ) - 2 := by
  obtain ⟨x, y, z, hx, hy, hz, ho, he, hf⟩ := Hopf.double_zero_general hb
    (response A 5) (response_cont A 5) (response_left A 5) (response_right A 5)
  apply transfer hd j (r := 5) (by omega) hx
  have hu : unitDir y ᵥ* slice A (padFirst a x) = 0 := unitDir_null he
  have hv : unitDir z ᵥ* slice A (padFirst a x) = 0 := unitDir_null hf
  have huv : unitDir y ⬝ᵥ unitDir z = 0 := by
    rw [unitDir, unitDir, smul_dotProduct, dotProduct_smul, ho, smul_zero, smul_zero]
  have hk := kernel_bound (h _) (unitDir_sq hy) (.inr (unitDir_sq hz)) huv hu hv
  rw [unitDir_sq hz, sub_sub, one_add_one_eq_two] at hk
  exact hk

end TensorFrontiers.TR19.Small
