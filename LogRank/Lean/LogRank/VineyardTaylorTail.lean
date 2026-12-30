module

public import LogRank.VineyardTaylorPrice

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

private theorem next_choose (D n : ℕ) :
    (D.choose (n+1):ℝ) ≤ (D.choose n:ℝ) * ((D:ℝ)+1) := by
  exact_mod_cast (show D.choose (n+1) ≤ D.choose n * (D+1) from calc
    _ ≤ D.choose (n+1) * (n+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = D.choose n * (D-n) := Nat.choose_succ_right_eq _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega))

private theorem mark {t : ℝ} (ht : 0 < t) (n D : ℕ) :
    t^(n+1) * (D.choose (n+2):ℝ) ≤
      t * ((D:ℝ)+1)^2 * (t^n * (D.choose n:ℝ)) := by
  have he := (next_choose D (n+1)).trans (mul_le_mul_of_nonneg_right (next_choose D n)
    (by positivity))
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t^(n+1))).trans_eq
    (by rw [pow_succ];ring)

private theorem tails {t : ℝ} (ht : 0 < t) (he : (1+t)^D ≤ 4) :
    (∑ n ∈ range D, t^(n+1) * (D.choose (n+2):ℝ)) ≤ 4*t*((D:ℝ)+1)^2 := by
  refine le_trans (sum_le_sum fun n _ => mark ht n D) ?_
  rw [← mul_sum]
  rw [add_comm,add_pow] at he
  simp only [one_pow,mul_one] at he
  have hl := (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ D))
    (f := fun n => t^n * (D.choose n:ℝ)) (fun _ _ _ => by positivity)).trans he
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ t*((D:ℝ)+1)^2)).trans_eq (by ring)

private theorem squares (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ s, (f i)^2 ≤ (∑ i ∈ s, f i)^2 := by
  rw [sq,Finset.sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hf j) hi) (hf i)

theorem shift_tail (ha : en a ≤ 1) (D : ℕ) (F : Series I)
    {t : ℝ} (ht : 0 < t) (he : (1+t)^D ≤ 4) :
    (∑ n : Fin D, t^(2*(n.val+1)) * en (shift D a F (n.val+2))) ≤
      16*t^2*((D:ℝ)+1)^5 * ∑ n ∈ range (D+1), en (F n) := by
  let E := ∑ n ∈ range (D+1), en (F n)
  have hE : 0 ≤ E := sum_nonneg fun _ _ => en_nn _
  let f := fun n : ℕ => t^(n+1) * (D.choose (n+2):ℝ)
  have hf (n : ℕ) : 0 ≤ f n := by unfold f;positivity
  have hb := (squares (range D) f hf).trans
    (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) (tails ht he) 2)
  rw [Fin.sum_univ_eq_sum_range (fun n => t^(2*(n+1)) * en (shift D a F (n+2))) D]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ ((D:ℝ)+1)*E)).trans_eq (by unfold E;ring))
  rw [Finset.sum_mul]
  refine sum_le_sum fun n _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (shift_en ha D F (n+2))
    (by positivity : 0 ≤ t^(2*(n+1))))
  rw [Nat.mul_comm 2,pow_mul]
  exact le_of_eq (by unfold f E;ring)

end Taylor

end LogRank.Vineyard
