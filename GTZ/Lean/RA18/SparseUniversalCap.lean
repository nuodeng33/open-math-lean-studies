module

public import RA18.SparseUniversalPrices
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The selected part of each witness is sparse on any failing set. This gives an operator bound independent of the number of witnesses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

namespace Data
variable (Q : Data A w)

private theorem sparse (R : ℝ) (v : ι → ℝ) (h : (Fintype.card ι : ℝ) ≤ R)
    (hz : ∃ i, v i = 0) :
    (∑ i, v i)^2 ≤ (R-1) * ∑ i, (v i)^2 := by
  classical
  obtain ⟨i,hi⟩ := hz
  let S := (univ : Finset ι).erase i
  have hc : (S.card : ℝ) ≤ R-1 := by
    have he : (S.card : ℝ)+1 = (Fintype.card ι:ℝ) := by
      exact_mod_cast (card_erase_add_one (mem_univ i)).trans (card_univ.trans rfl)
    linarith only [h,he]
  have hs : ∑ j ∈ S, v j = ∑ j, v j := by
    simpa only [S,hi,add_zero] using sum_erase_add univ v (mem_univ i)
  have ht : ∑ j ∈ S, (v j)^2 = ∑ j, (v j)^2 := by
    have h0 : (v i)^2 = 0 := sq_eq_zero_iff.mpr hi
    exact (add_zero _).symm.trans ((congrArg ((∑ j ∈ S, (v j)^2) + ·) h0.symm).trans
      (sum_erase_add univ (fun j => (v j)^2) (mem_univ i)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonnegative v))
  have hu := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hs,ht,sq] using hu

theorem cross (u : I → ℝ) :
    ∑ S, Q.p S * ((u ⬝ᵥ (fun i => Q.b i.val S)) *
      (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S))) = 0 := by
  simp only [dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hh := Q.centered j.val i.val
  refine Eq.trans ?_ ((congrArg (fun z : ℝ =>
    (u j / Real.sqrt (w j.val) * u i * Real.sqrt (w i.val)) * z) hh).trans (mul_zero _))
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  unfold b
  ring

theorem domination (u : I → ℝ) :
    (∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.b i.val S))^2) ≤
      ∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.pay i.val S))^2 := by
  have ha (S) : u ⬝ᵥ (fun i => Q.pay i.val S) = (u ⬝ᵥ (fun i => Q.b i.val S)) +
      (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S)) := by
    exact dotProduct_add _ _ _
  have hb := Q.cross u
  refine le_trans (b := (∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.b i.val S))^2) +
    2 * ∑ S, Q.p S * ((u ⬝ᵥ (fun i => Q.b i.val S)) *
      (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S)))) (by rw [hb,mul_zero,add_zero]) ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [ha]
  linarith only [mul_nonneg (Q.cert.nonneg S)
    (sq_nonneg (u ⬝ᵥ (fun i => Real.sqrt (w i.val) * Q.val i.val S)))]

theorem cap (hc : I.card = r) (hi : ¬ Wins A w I) {u : I → ℝ} (hu : sq u = 1) :
    (∑ S, Q.p S * (u ⬝ᵥ (fun i => Q.b i.val S))^2) ≤ (r:ℝ)-1 := by
  have hh (S : Tests A w) : ∃ i : I, u i * Q.pay i.val S = 0 := by
    obtain ⟨hs,hs'⟩ := mem_tight.mp S.property
    have hn : ¬ I ⊆ S.val := by
      intro h
      exact hi ((eq_of_subset_of_card_le h (hs.trans hc.symm).le).symm ▸ hs')
    obtain ⟨i,hI,hS⟩ := not_subset.mp hn
    exact ⟨⟨i,hI⟩,by rw [Q.pay_zero hS,mul_zero]⟩
  have hd (i : I) : (∑ S, Q.p S * (u i * Q.pay i.val S)^2) = (u i)^2 := by
    simp_rw [mul_pow,mul_left_comm (Q.p _) ((u i)^2),← mul_sum,Q.pay_sq,mul_one]
  refine (Q.domination u).trans ?_
  have hs : (∑ S, Q.p S * (((r:ℝ)-1) * ∑ i : I, (u i * Q.pay i.val S)^2)) =
      (r:ℝ)-1 := by
    simp_rw [mul_left_comm (Q.p _) ((r:ℝ)-1)]
    rw [← mul_sum]
    have ht (S : Tests A w) : (Q.p S * ∑ i : I, (u i * Q.pay i.val S)^2) =
        (∑ i : I, Q.p S * (u i * Q.pay i.val S)^2) := mul_sum _ _ _
    simp_rw [ht]
    rw [sum_comm]
    simp_rw [hd]
    exact (congrArg (fun z : ℝ => ((r:ℝ)-1)*z) hu).trans (mul_one _)
  exact (sum_le_sum (s := univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (sparse (r:ℝ) (fun i : I => u i * Q.pay i.val S)
      (by rw [Fintype.card_coe,hc]) (hh S)) (Q.cert.nonneg S))).trans_eq hs

end Data

end RA18.Weight.Universal
