module

public import LogRank.CubeSupport

/-! A scaled Walsh sign matrix excludes a large shattered
cube at fixed margin. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

def walsh (n : ℕ) : Matrix (Bits n) (Bits n) ℝ := Matrix.of character

theorem walsh_unit (x y : Bits n) : |walsh n x y| = 1 := by
  have h (i : Fin n) : |phase (x i) (y i)| = 1 := by
    unfold phase
    split <;> norm_num
  simp only [walsh,Matrix.of_apply,character,Finset.abs_prod,h,prod_const_one]

theorem walsh_gram (n : ℕ) : walsh n * (walsh n)ᵀ = ((2:ℝ)^n) • 1 := by
  ext x y
  let f (i : Fin n) (b : Bool) := phase (x i) b * phase (y i) b
  have h (i) : ∑ b, f i b = if x i=y i then 2 else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [f,phase,hx,hy]
  have ht : (walsh n * (walsh n)ᵀ) x y = ∏ i, ∑ b, f i b := by
    rw [Matrix.mul_apply,Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [walsh,Matrix.of_apply,transpose_apply,character,f,prod_mul_distrib]
  rw [ht,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [h]
  by_cases he : x=y
  · subst y
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he,mul_zero]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem walsh_size (n : ℕ) (t : ℝ) :
    (t • walsh n).det^2 = (t^2*(2:ℝ)^n)^(2^n) := by
  have hh := congrArg Matrix.det (walsh_gram n)
  rw [det_mul,det_transpose,← sq,det_smul,det_one,mul_one] at hh
  rw [det_smul,mul_pow,hh]
  simp only [Bits,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,mul_pow]
  ring

theorem exclude (hb : Bounded a) {e : Bits n ↪ Fin r} {u : Bits n → ℝ}
    (ht : 0 ≤ t) (hs : Realize a e u t) : t^2*2^n ≤ 1 := by
  have hm (i j) : |(t • walsh n) i j| ≤ t := by
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,walsh_unit,abs_of_nonneg ht,mul_one]
  have hh := sq_le_sq.mpr (show |(t • walsh n).det| ≤ |(1:ℝ)| by
    simpa using hb.cube hs _ hm)
  rw [walsh_size,one_pow] at hh
  by_contra! hn
  exact hh.not_gt (one_lt_pow₀ hn (Nat.two_pow_pos n).ne')

end LogRank.Charts
