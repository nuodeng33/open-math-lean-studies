module

public import LogRank.ErasureReward

/-! Exponential scoring on a true cube for arbitrary predictors of bounded shattering dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Real

variable {E : Matrix X Y ℝ} {α t u : ℝ}

theorem average [Fintype I] {w : I → ℝ} {a : ℝ}
    (h : (∑ i, exp (w i)) ≤ Fintype.card I * exp a) :
    (∑ i, w i) ≤ Fintype.card I * a := by
  have ht := sum_le_sum (s := univ) (fun i _ => add_one_le_exp (w i - a))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    exp_sub,← sum_div] at ht
  linarith only [ht,(div_le_iff₀ (exp_pos a)).mpr h]

def gain (g : X → Y → Bool) (l : Fin n ↪ X) (y : (Fin n → Bool) ↪ Y) :=
  ∑ w, score w (fun i => g (l i) (y w))

theorem pressure [Fintype Y] {g : X → Y → Bool} (hg : Small g 0 d)
    (l : Fin n ↪ X) (y : (Fin n → Bool) ↪ Y)
    (ht : 0 < t) (hu : t ≤ 1) (u : ℝ) :
    u*gain g l y ≤ 2^n*(n*log ((1+exp u)/2) + n*log (1+t) - d*log t) := by
  let D := patterns g 0 l
  let v := fun w i => g (l i) (y w)
  have hv (w : Fin n → Bool) : ∃ P ∈ D, unpack P = v w :=
    ⟨word g l (y w),mem_patterns.mpr ⟨_,fun i => rfl,rfl⟩,unpack_word _ _ _⟩
  have hh := (library_reward D v hv u).trans
    (mul_le_mul_of_nonneg_right (hg.exponential l ht hu) (by positivity))
  have hc : (Fintype.card (Fin n → Bool):ℝ) = 2^n := by simp
  rw [← hc]
  unfold gain
  rw [mul_sum]
  apply average
  apply hh.trans_eq
  rw [hc,add_sub_assoc,exp_add,Real.exp_natCast_mul,exp_log (by positivity),div_pow]
  field_simp

theorem score_bound [Fintype Y] {g : X → Y → Bool} (hg : Small g 0 d)
    (l : Fin n ↪ X) (y : (Fin n → Bool) ↪ Y)
    (hs : 2^n*n*α ≤ gain g l y) (ht : 0 < t) (hu : t ≤ 1) (h0 : 0 ≤ u) :
    (n:ℝ)*(u*α-log ((1+exp u)/2)-log (1+t)) ≤ d*(-log t) := by
  have hh := (mul_le_mul_of_nonneg_left hs h0).trans (pressure hg l y ht hu u)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^n by positivity)
  linarith only [hh]

end LogRank.Erasure
