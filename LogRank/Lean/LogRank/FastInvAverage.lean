module

public import LogRank.FastInvPrefix

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {N : ℕ}

theorem sqMean_diff (F G : (I → ℂ) → ℂ) :
    sqMean N (F-G) ≤ 2*(sqMean N F + sqMean N G) := by
  rw [sqMean,sqMean,sqMean,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Pi.sub_apply,← mul_add,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (prob_nn x)
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (scalar_square _ _)

theorem sqMean_triangle (F G H : (I → ℂ) → ℂ) :
    sqMean N (F-H) ≤ 2*(sqMean N (F-G) + sqMean N (G-H)) := by
  have hh := sqMean_diff (N := N) (F-G) (H-G)
  rw [sub_sub_sub_cancel_right] at hh
  have he : sqMean N (H-G) = sqMean N (G-H) := by
    simp only [sqMean,Pi.sub_apply,Complex.normSq_eq_norm_sq,norm_sub_rev (H _)]
  rwa [he] at hh

theorem sqMean_unfold (F G : (I → ℂ) → ℂ) :
    sqMean N F ≤ 2*(sqMean N (F-G)+sqMean N G) := by
  have hh := sqMean_triangle (N := N) F G 0
  rwa [sub_zero,sub_zero] at hh

theorem sqMean_list (S : Finset J) (F : J → (I → ℂ) → ℂ) {a : ℝ}
    (h : ∀ i ∈ S, sqMean N (F i) ≤ a) :
    sqMean N (fun g => ∑ i ∈ S, F i g) ≤ (S.card:ℝ)^2*a := by
  have he (g : I → ℂ) : Complex.normSq (∑ i ∈ S, F i g) ≤
      S.card * ∑ i ∈ S, Complex.normSq (F i g) := by
    simp only [Complex.normSq_eq_norm_sq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖F i g‖)
  rw [sqMean]
  apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he (coord x)) (prob_nn x)).trans
  have hh := sum_le_card_nsmul S (fun i => sqMean N (F i)) a h
  rw [nsmul_eq_mul] at hh
  apply le_trans _ (show (S.card:ℝ)*∑ i ∈ S, sqMean N (F i) ≤ _ from
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (S.card:ℝ))).trans_eq (by ring))
  simp only [sqMean,mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem prob_total (N : ℕ) (I : Type) [Fintype I] : (∑ x : Nodes I N, prob x) = 1 := by
  have he := mean_product (I := I) (N := N) (fun _ => 0) (fun _ => 0)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  apply Complex.ofReal_injective
  simpa [mean] using he

theorem sqMean_fourth (F : (I → ℂ) → ℂ) :
    sqMean N F ^ 2 ≤ sqMean N (fun g => F g * F g) := by
  let q (g : Nodes I N) := Complex.normSq (F (coord g))
  let a := sqMean N F
  have hn : 0 ≤ ∑ g, prob g * (q g-a)^2 :=
    sum_nonneg fun g _ => mul_nonneg (prob_nn _) (sq_nonneg _)
  have he (g : Nodes I N) :
      prob g * (q g-a)^2 = prob g * (q g*q g) - (prob g*q g)*(2*a) + prob g*a^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,prob_total] at hn
  change 0 ≤ (∑ g, prob g * (q g*q g)) - a*(2*a) + 1*a^2 at hn
  conv_rhs => rw [sqMean]
  simp only [map_mul]
  change a^2 ≤ ∑ g, prob g * (q g*q g)
  linarith

end LogRank.Square.Fast
