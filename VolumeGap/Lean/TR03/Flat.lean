module

public import TR03.Model
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log

/-! Real flat orthogonal systems at every dyadic order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset

structure Flat {γ : Type*} [Fintype γ] [DecidableEq γ] (z : γ) where
  entry : γ → γ → ℝ
  square : ∀ i j, entry i j * entry i j = 1
  top : ∀ j, entry z j = 1
  columns : ∀ i j, ∑ v, entry v i * entry v j =
    if i = j then (Fintype.card γ : ℝ) else 0

private theorem dyadic_H (d : ℕ) : ∃ H : Sq (Fin (2^d)), H.IsHadamard := by
  induction d with
  | zero =>
    rw [pow_zero]
    refine ⟨1,⟨?_,?_,?_⟩⟩
    · intro i j
      rw [Subsingleton.elim i j,Matrix.one_apply_eq]
      exact one_mem _
    · simp
    · simp
  | succ d ih =>
    obtain ⟨H,hH⟩ := ih
    let B : Sq (Fin 2) := !![1, 1; 1, -1]
    have hB : B.IsHadamard := by
      constructor
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [B,Unitary.mem_iff]
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,
          Matrix.one_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,
          Matrix.one_apply]
    rw [pow_succ]
    exact ⟨_,(hH.kronecker hB).reindex finProdFinEquiv finProdFinEquiv⟩

theorem flat_exists {t : ℕ} (z : Fin t) {d : ℕ} (h : t = 2^d) : Nonempty (Flat z) := by
  subst t
  obtain ⟨H,hH⟩ := dyadic_H d
  have hs (u v : Fin (2^d)) : H u v * H u v = 1 := by
    have hv := (hH.apply_mem u v).1
    simpa using hv
  refine ⟨⟨fun v i => H v i * H z i,?_,hs z,?_⟩⟩
  · intro i j
    rw [mul_mul_mul_comm,hs,hs,one_mul]
  intro i j
  have he := hH.conjTranspose_mul
  rw [conjTranspose_eq_transpose_of_trivial] at he
  have hv : ∑ v, H v i * H v j = (Fintype.card (Fin (2^d)) : ℝ) *
      (if i = j then 1 else 0) := by
    change (Hᵀ * H) i j = _
    rw [he,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  calc
    _ = (∑ v, H v i * H v j) * (H z i * H z j) := by
      rw [sum_mul]
      exact sum_congr rfl fun v _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [hv]
      by_cases hi : i = j
      · subst j
        simp [hs]
      simp [hi]

theorem choose_dyadic {n p : ℕ} (hp : 0 < p) (hn : p ≤ n) :
    ∃ t d : ℕ, t+1 = 2^d ∧ (t+1)*p ≤ n ∧ n < 2*((t+1)*p) := by
  let d := Nat.log 2 (n / p)
  have he : 2^d ≤ n / p := Nat.pow_log_le_self _ ((Nat.div_pos hn hp).ne')
  have hu : n / p < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 0 < 2^d := by positivity
  refine ⟨2^d-1,d,by omega,?_,?_⟩
  · rw [Nat.sub_add_cancel ht]
    exact (Nat.le_div_iff_mul_le hp).mp he
  · rw [Nat.sub_add_cancel ht,← mul_assoc,mul_comm 2 (2^d),← pow_succ]
    exact (Nat.div_lt_iff_lt_mul hp).mp hu

end TR03
