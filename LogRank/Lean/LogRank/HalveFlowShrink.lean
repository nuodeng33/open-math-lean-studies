module

public import LogRank.HalveFlowSpectral

/-! A row contraction and the exact increase of its inverse-transpose cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open BinaryGrowth StatePick
variable {H : Type} [Fintype H]

private theorem diag_test {X : Matrix H H ℝ} (V : View X) (a x : H → ℝ) :
    test (rebuild V.O a) x = ∑ i, ((V.Oᵀ *ᵥ x) i)^2 * (a i)^2 := by
  have hs : (rebuild V.O a)ᵀ = rebuild V.O a := by
    simp only [rebuild, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  rw [test_cov, hs, build_prod V.right, coord_ray]
  simp only [sq]

private theorem diag_unit {X : Matrix H H ℝ} (V : View X) :
    rebuild V.O (fun _ => 1) = 1 := by
  simp only [rebuild, diagonal_one, Matrix.mul_one, V.left]

private theorem charge {J : Matrix H H ℝ} (V : View (Jᵀ * J)) (x : H → ℝ) :
    test J x = ∑ i, ((V.Oᵀ *ᵥ x) i)^2 * V.d i := by
  rw [test_cov]
  conv => lhs; arg 2; arg 1; rw [V.eq]
  rw [coord_ray]

private theorem half_drop {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    a ≤ 2 * (1 - (√(1+a))⁻¹ ^ 2) := by
  rw [inv_pow, sq_sqrt (by positivity : 0 ≤ 1+a)]
  have hp : 0 < 1+a := by positivity
  field_simp
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

private theorem update (J : Matrix H H ℝ) (hj : Contractive J) :
    ∃ T U : Matrix H H ℝ, Cuts T J ∧ Tᵀ * U = 1 ∧
        ∀ x, test U x = x ⬝ᵥ x + test J x := by
  let V := see (gram_psd J)
  let a : H → ℝ := fun i => √(1 + V.d i)
  have ha (i : H) : 0 < a i := Real.sqrt_pos.mpr (by linarith only [V.nn i])
  have hb (i : H) : V.d i ≤ 1 := by
    have h := hj (V.O.col i)
    rw [test_cov, spectral_col V, dotProduct_smul, smul_eq_mul, spectral_unit, mul_one] at h
    exact h
  let T := rebuild V.O (fun i => (a i)⁻¹)
  let U := rebuild V.O a
  have hd (x : H → ℝ) : test J x ≤ 2 * (x ⬝ᵥ x - test T x) := by
    dsimp only [T]
    rw [charge V, ← coord_norm V x, diag_test,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have ht := mul_le_mul_of_nonneg_left (half_drop (V.nn i) (hb i))
        (sq_nonneg ((V.Oᵀ *ᵥ x) i))
    dsimp only [a]
    linarith only [ht]
  refine ⟨T,U,⟨fun x => ?_,hd⟩,?_,?_⟩
  · linarith only [hd x, test_nonneg J x]
  · have hs : Tᵀ = T := by
      simp only [T,rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
    rw [hs]
    change rebuild V.O _ * rebuild V.O _ = _
    rw [build_prod V.right]
    simpa only [inv_mul_cancel₀ (ha _).ne'] using diag_unit V
  · intro x
    dsimp only [U]
    rw [diag_test, charge V, ← coord_norm V x, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [a]
    rw [sq_sqrt (by linarith only [V.nn i] : 0 ≤ 1 + V.d i)]
    ring

theorem shrink {C W P : Matrix H H ℝ} (hc : Contractive C) (hw : Cᵀ * W = 1)
    (hp : Contractive P) :
    ∃ T W' : Matrix H H ℝ, Cuts T (P * Cᵀ) ∧ (T * C)ᵀ * W' = 1 ∧
      ∀ x, test W' x ≤ test W x + test P x := by
  have hj : Contractive (P * Cᵀ) := by
    intro x
    rw [test, ← mulVec_mulVec]
    exact (hp _).trans (hc.trans x)
  obtain ⟨T,U,ht,hu,hq⟩ := update _ hj
  refine ⟨T,U*W,ht,?_,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ,hu,Matrix.one_mul,hw]
  intro x
  have he := hq (W *ᵥ x)
  simp only [test, ← mulVec_mulVec] at he ⊢
  have hx : Cᵀ *ᵥ (W *ᵥ x) = x := by rw [mulVec_mulVec,hw,one_mulVec]
  rw [hx] at he
  exact he.le

end LogRank.HalveFlow
