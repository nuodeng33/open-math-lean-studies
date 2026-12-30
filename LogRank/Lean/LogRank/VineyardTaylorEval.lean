module

public import LogRank.VineyardTaylorBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

theorem form_split (F : Tape I (m+1) → ℝ) (z : I → ℝ) :
    form F z = ∑ i, z i * form (fun w => F (Match.cons i w)) z := by
  rw [form, Match.sum_cons]
  refine sum_congr rfl fun i _ => ?_
  rw [form,mul_sum]
  exact sum_congr rfl fun w _ => by
    rw [Fin.prod_univ_succ]
    simp only [Match.cons_zero,Match.cons_succ]
    ring

theorem form_under (a z : I → ℝ) (H : I → Series I) (n : ℕ) :
    form (under a H n) z = ∑ i, -a i * form (H i n) z := by
  simp only [form,under,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def prepend (H : I → Series I) : Series I
  | 0 => 0
  | n+1 => fun w => H (w 0) n (Match.tail w)

theorem step_eval (a z : I → ℝ) (H : I → Series I) (D : ℕ)
    (hz : ∀ i, H i D = 0) :
    value D (step a H) z = ∑ i, (z i - a i) * value D (H i) z := by
  have he (n : ℕ) :
      form (step a H n) z = form (prepend H n) z + ∑ i, -a i * form (H i n) z := by
    rw [← form_under]
    cases n <;> simp only [step,prepend,form,Pi.zero_apply,Pi.add_apply,zero_mul,
      sum_const_zero,zero_add,add_mul,sum_add_distrib]
  have hp : (∑ n ∈ range (D+1), form (prepend H n) z) =
      ∑ i, z i * value D (H i) z := by
    rw [sum_range_succ']
    have hc (n : ℕ) : form (prepend H (n+1)) z = ∑ i, z i * form (H i n) z := by
      rw [form_split]
      simp only [prepend,Match.cons_zero,Match.tail_cons]
    have h₀ : form (prepend H 0) z = 0 := by simp [prepend,form]
    simp only [hc,h₀,add_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    change (∑ n ∈ range D, z i * form (H i n) z) =
      z i * ∑ n ∈ range (D+1), form (H i n) z
    rw [sum_range_succ,hz]
    simp [form,mul_sum]
  change (∑ n ∈ range (D+1), form (step a H n) z) = _
  simp only [he,sum_add_distrib,hp]
  rw [sum_comm (s := range _),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  change z i * value D (H i) z + -a i * value D (H i) z = _
  ring

theorem block_eval (a z : I → ℝ) (F : Tape I m → ℝ) (hm : m ≤ D) :
    value D (block a F) z = form F (z-a) := by
  induction m with
  | zero =>
    rw [value,sum_range_succ']
    simp [block,constant,form]
  | succ m ih =>
    rw [block,step_eval _ _ _ _ (fun i => block_zero (by omega)),form_split]
    exact sum_congr rfl fun i _ => by rw [ih _ (by omega),Pi.sub_apply]

theorem shift_eval (D : ℕ) (F : Series I) (a z : I → ℝ) :
    value D F (z-a) = value D (shift D a F) z := by
  have hs (n : ℕ) : form (shift D a F n) z =
      ∑ m ∈ range (D+1), form (block a (F m) n) z := by
    simp only [form,shift,Finset.sum_apply,sum_mul]
    rw [sum_comm]
  change _ = ∑ n ∈ range (D+1), form (shift D a F n) z
  simp only [hs]
  rw [sum_comm (s := range (D+1)) (t := range (D+1))]
  exact sum_congr rfl fun m hm =>
    (block_eval a z (F m) (Nat.lt_succ_iff.mp (mem_range.mp hm))).symm

end Taylor

end LogRank.Vineyard
