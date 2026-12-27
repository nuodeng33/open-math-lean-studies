module

public import RA18.SparseRequiredOrientation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same nonnegative prices bound the squared sum of all exchanged readings at each nonpositive direction. Single-coordinate terms have no slack in this comparison. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

namespace Data
variable (Q : Data A w)

private theorem rows_bound (g : I → Tests A w → ℝ) (v : I → ℝ) :
    (∑ S, Q.p S * (v ⬝ᵥ (fun i => g i S))^2) ≤
      sq v * ∑ i : I, ∑ S, Q.p S * (g i S)^2 := by
  have hh (S) : (v ⬝ᵥ (fun i => g i S))^2 ≤ sq v * ∑ i, (g i S)^2 :=
    sum_mul_sq_le_sq_mul_sq univ v (fun i => g i S)
  refine le_trans (sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (hh S) (Q.cert.nonneg S)) ?_
  simp_rw [mul_left_comm (Q.p _) (sq v)]
  rw [← mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]

theorem energy_exact (u : I → ℝ) :
    ∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.pay i.val S))^2 =
      (∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.b i.val S))^2) +
        ∑ S, Q.p S * (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S))^2 := by
  have ha (S) : u ⬝ᵥ (fun i => Q.pay i.val S) = (u ⬝ᵥ (fun i => Q.b i.val S)) +
      (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S)) :=
    dotProduct_add _ _ _
  refine Eq.trans ?_ (add_zero _)
  conv_rhs => rhs;rw [← mul_zero (2:ℝ),← Q.cross u]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [ha]
  ring

theorem products_unit (u : I → ℝ) :
    (∑ S, Q.p S * sq (Q.coeff u S)) = sq u := by
  have hd (i : I) : (∑ S, Q.p S * (u i * Q.pay i.val S)^2) = (u i)^2 := by
    simp_rw [mul_pow,mul_left_comm (Q.p _) ((u i)^2),← mul_sum,Q.pay_sq,mul_one]
  simp only [coeff,sq,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hd i

variable [DecidableEq ι]

theorem estimate (x : Fin r → ℝ) (hn : gap A w Iᶜ x ≤ 0) :
    (∑ S, Q.p S * ((left A w I *ᵥ x) ⬝ᵥ (fun i => Q.pay i.val S))^2) ≤
      sq (left A w I *ᵥ x) * ∑ i, w i := by
  let u := left A w I *ᵥ x
  let v := right A w I *ᵥ x
  have hq := Q.rows_bound (I := Iᶜ) (fun j => Q.q j.val) v
  simp_rw [Q.q_sq] at hq
  have hb (S) : (v ⬝ᵥ (fun j => Q.q j.val S))^2 =
      (u ⬝ᵥ (fun i => Q.b i.val S))^2 := by
    have he := Q.relation I S x
    rw [dotProduct_comm v,dotProduct_comm u,eq_neg_of_add_eq_zero_right he,neg_sq]
  simp_rw [hb] at hq
  have hd (i : I) : ∑ S, Q.p S * (Real.sqrt (w i.val) * Q.val i.val S)^2 = w i.val := by
    simp_rw [mul_pow,Real.sq_sqrt (Q.hm.pos i.val).le,mul_left_comm (Q.p _) (w i.val),
      ← mul_sum,show (∑ S, Q.p S * (Q.val i.val S)^2) = 1 from Q.cert.unit _,mul_one]
  have hp := Q.rows_bound (I := I) (fun i S => Real.sqrt (w i.val) * Q.val i.val S) u
  simp_rw [hd] at hp
  have hv : sq v ≤ sq u := sub_nonpos.mp ((Q.slack I x).symm.trans_le hn)
  have ht := hq.trans (mul_le_mul_of_nonneg_right hv
    (sum_nonneg fun i _ => (Q.hm.pos i.val).le))
  rw [Q.energy_exact]
  refine (add_le_add ht hp).trans_eq ?_
  rw [← mul_add,show (∑ i : I, w i.val) = ∑ i ∈ I, w i from sum_attach I w,
    show (∑ j : ↥Iᶜ, w j.val) = ∑ j ∈ Iᶜ, w j from sum_attach Iᶜ w,
    add_comm,sum_add_sum_compl]

end Data

end RA18.Weight.Universal
