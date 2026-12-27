module

public import RA18.SparseRequiredSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative lower bound forces a fully supported witness with prescribed signs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

private theorem restricted_sum (v : ι → ℝ) (hs : 0 ≤ ∑ i, v i) {j : ι}
    (hj : v j ≤ 0) : (∑ i, v i)^2 ≤ (Fintype.card ι - 1:ℝ) * sq v := by
  classical
  let S := (univ : Finset ι).erase j
  have hc : (S.card : ℝ) = Fintype.card ι - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (card_erase_add_one (mem_univ j)).trans (card_univ.trans rfl)
  have ht : ∑ i, v i ≤ ∑ i ∈ S, v i :=
    (sum_erase_add univ v (mem_univ j)).symm.le.trans (add_le_of_nonpos_right hj)
  have hu := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hu
  rw [← hc]
  exact (pow_le_pow_left₀ hs ht 2).trans (hu.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)))

theorem signs (v : ι → ℝ)
    (h : (Fintype.card ι - 1:ℝ)*sq v < (∑ i, v i)^2) :
    (∀ i, 0 < v i) ∨ (∀ i, v i < 0) := by
  rcases le_total 0 (∑ i, v i) with hs|hs
  · exact Or.inl fun i => lt_of_not_ge fun hi => h.not_ge (restricted_sum v hs hi)
  refine Or.inr fun i => lt_of_not_ge fun hi => h.not_ge ?_
  have hn : 0 ≤ ∑ i, -v i := by rw [sum_neg_distrib];exact neg_nonneg.mpr hs
  simpa only [sum_neg_distrib,neg_sq,sq] using
    restricted_sum (fun i => -v i) hn (neg_nonpos.mpr hi)

namespace Data
variable (Q : Data A w)

def coeff (u : I → ℝ) (S : Tests A w) (i : I) := u i * Q.pay i.val S

theorem coeff_sum {u : I → ℝ} (hu : sq u = 1) :
    ∑ S, Q.p S * sq (Q.coeff u S) = 1 := by
  have hd (i : I) : (∑ S, Q.p S * (u i * Q.pay i.val S)^2) = (u i)^2 := by
    simp_rw [mul_pow,mul_left_comm (Q.p _) ((u i)^2),← mul_sum,Q.pay_sq,mul_one]
  simp only [coeff,sq,mul_sum]
  rw [sum_comm]
  simp_rw [hd]
  exact hu

theorem chosen {u : I → ℝ} (hu : sq u = 1)
    (hb : (I.card : ℝ)-1 < ∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.pay i.val S))^2) :
    ∃ S, 0 < Q.p S ∧
      ((∀ i : I, 0 < Q.coeff u S i) ∨ (∀ i : I, Q.coeff u S i < 0)) := by
  by_contra! hm
  apply hb.not_ge
  rw [← mul_one ((I.card:ℝ)-1)]
  conv_rhs => rhs;rw [← Q.coeff_sum hu]
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_left_comm ((I.card:ℝ)-1)]
  rcases (Q.cert.nonneg S).eq_or_lt with h|h
  · simp only [← h,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ h.le
  by_contra! hh
  have h₀ : ((Fintype.card ↥I : ℝ)-1)*sq (Q.coeff u S) <
      (∑ i, Q.coeff u S i)^2 := by
    rw [Fintype.card_coe]
    exact hh
  rcases signs _ h₀ with hp|hp
  · obtain ⟨i,hi⟩ := (hm S h).1
    exact (hp i).not_ge hi
  obtain ⟨i,hi⟩ := (hm S h).2
  exact (hp i).not_ge hi

theorem chosen_nonzero {u : I → ℝ} {S : Tests A w} {i : I}
    (h : Q.coeff u S i ≠ 0) :
    i.val ∈ S.val ∧ (A *ᵥ Q.z S) i.val ≠ 0 ∧ u i ≠ 0 := by
  refine ⟨Classical.byContradiction (fun hin => h ?_),fun hz => h ?_,fun hu => h ?_⟩
  · rw [coeff,Q.pay_zero hin,mul_zero]
  · simp [coeff,pay,b,dev,val,hz]
  rw [coeff,hu,zero_mul]

variable [DecidableEq ι]
theorem beyond (I : Finset ι) {u : I → ℝ} (hu : sq u = 1)
    (hs : ∀ v, u ⬝ᵥ v = 0 →
      ∃ x, left A w I *ᵥ x = v ∧ sq (right A w I *ᵥ x) ≤ sq v) :
    (I.card:ℝ) - ∑ i, w i ≤ ∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.pay i.val S))^2 := by
  have ht : (∑ S, Q.p S * sq (fun i : I => Q.b i.val S)) =
      ((I.card:ℝ)-∑ i, w i) + ∑ S, Q.p S * sq (fun j : ↥Iᶜ => Q.q j.val S) := by
    simp only [sq,mul_sum]
    rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset ↥Iᶜ))]
    simp_rw [Q.b_sq,Q.q_sq]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,
      show (∑ i : I, w i.val) = ∑ i ∈ I, w i from sum_attach I w,
      show (∑ j : ↥Iᶜ, w j.val) = ∑ j ∈ Iᶜ, w j from sum_attach Iᶜ w,
      ← sum_add_sum_compl I w]
    ring
  have hp := sum_le_sum (s := univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (projected hu hs (Q.relation I S)) (Q.cert.nonneg S))
  simp only [mul_add,sum_add_distrib] at hp
  rw [ht] at hp
  exact (le_of_add_le_add_right hp).trans (Q.domination u)

end Data

end RA18.Weight.Universal
