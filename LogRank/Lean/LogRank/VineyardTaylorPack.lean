module

public import LogRank.VineyardTaylor
public import LogRank.VineyardTensorBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

def pack (D : ℕ) (θ : ℝ) (G : Series I) : Joint I Unit D → ℝ :=
  fun p => if p.1.val = 0 then 0
    else 2 * (2*θ)^p.1.val * G (p.1.val+1) p.2.1

theorem offset (f : ℕ → ℝ) (h0 : f 0 = 0) (hd : f D = 0) :
    (∑ n : Fin D, f n.val) = ∑ n : Fin D, f (n.val+1) := by
  rw [Fin.sum_univ_eq_sum_range f D,Fin.sum_univ_eq_sum_range (fun n => f (n+1)) D]
  have h := sum_range_succ' f D
  rw [sum_range_succ,h0,hd,add_zero,add_zero] at h
  exact h

theorem pack_energy {G : Series I} (hz : ∀ n, D < n → G n = 0) (θ : ℝ) :
    en (pack D θ G) =
      4 * ∑ n : Fin D, (2*θ)^(2*(n.val+1)) * en (G (n.val+2)) := by
  let f := fun n : ℕ => if n = 0 then 0 else (2*(2*θ)^n)^2 * en (G (n+1))
  have h0 : f 0 = 0 := by simp [f]
  have hd : f D = 0 := by simp [f,hz _ (Nat.lt_succ_self D),en]
  have h : en (pack D θ G) = ∑ n : Fin D, f n.val := by
    rw [joint_en]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.val = 0
    · simp [pack,f,en,hn]
    simp only [en_sum,pack,ite_eq_right hn,Fintype.sum_unique,mul_pow,f,mul_sum]
  rw [h,offset f h0 hd,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [f,ite_eq_right (Nat.succ_ne_zero n.val),mul_pow,Nat.mul_comm 2 (n.val+1),
    pow_mul]
  ring

end Taylor

end LogRank.Vineyard
