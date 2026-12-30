module

public import LogRank.ArcSpace

/-! Basic estimates for fourth moments of finite arrays. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}

variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

theorem four_nn (N : ℕ) (X : U → (I → ℂ) → ℂ) : 0 ≤ four N X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sqMean_nn _

theorem four_sum (N : ℕ) (X : U → (I → ℂ) → ℂ) :
    four N X = ∑ g : Nodes I N, prob g * ce (fun i => X i (coord g)) ^ 2 := by
  rw [show four N X = vsq N (fun p : U × U => fun g => X p.1 g * X p.2 g) by
    rw [vsq,Fintype.sum_prod_type]; rfl,vsq_ce]
  refine sum_congr rfl fun g _ => ?_
  rw [sq,← ce_ct]
  rfl

theorem ce_pos (x : U → ℂ) : 0 ≤ ce x := sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem ce_both (x y : U → ℂ) :
    ce (fun i => x i + y i) ^ 2 ≤ 8 * (ce x ^ 2 + ce y ^ 2) := by
  have hh : ce (fun i => x i + y i) ≤ 2 * (ce x + ce y) := by
    rw [ce_sum,ce_sum x,ce_sum y]
    simp only [Complex.add_re,Complex.add_im]
    exact (add_le_add (en_add (fun i => (x i).re) (fun i => (y i).re))
      (en_add (fun i => (x i).im) (fun i => (y i).im))).trans_eq (by ring)
  exact (pow_le_pow_left₀ (ce_pos _) hh 2).trans (by nlinarith only [sq_nonneg (ce x-ce y)])

theorem four_add (N : ℕ) (X Y : U → (I → ℂ) → ℂ) :
    four N (fun i g => X i g + Y i g) ≤ 8 * (four N X + four N Y) := by
  rw [four_sum,four_sum,four_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun g _ => ?_
  exact (mul_le_mul_of_nonneg_left
    (ce_both (fun i => X i (coord g)) (fun i => Y i (coord g))) (prob_nn g)).trans_eq (by ring)

theorem four_scale (N : ℕ) (X : U → (I → ℂ) → ℂ) (c : ℝ) :
    four N (fun i g => (c:ℂ) * X i g) = c^4 * four N X := by
  simp only [four_sum,ce,map_mul,Complex.normSq_ofReal,← mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem four_act (N : ℕ) (X : U → (I → ℂ) → ℂ) {M : Matrix V U ℝ} {c : ℝ}
    (_hc : 0 ≤ c) (hm : Cost M c) :
    four N (fun i g => applyC M (fun a => X a g) i) ≤ c^2 * four N X := by
  rw [four_sum,four_sum,mul_sum]
  refine sum_le_sum fun g _ => ?_
  have hb := pow_le_pow_left₀ (ce_pos _) (complex_cost hm (fun i => X i (coord g))) 2
  rw [mul_pow] at hb
  exact (mul_le_mul_of_nonneg_left hb (prob_nn _)).trans_eq (mul_left_comm _ _ _)

theorem four_eqv (N : ℕ) (X : U → (I → ℂ) → ℂ) (e : V ≃ U) :
    four N (fun i => X (e i)) = four N X := by
  rw [four_sum,four_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [ce,Equiv.sum_comp e (fun i => Complex.normSq (X i (coord g)))]

end LogRank.Square.Fast.Arc
