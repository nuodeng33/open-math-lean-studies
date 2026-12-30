module

public import LogRank.VineyardCloud

/-! In the linear block the passive coordinate costs nothing in operator norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

namespace BandCost

def headCoeff {d : ℕ} (u : Joint I J (d+1) → ℝ) (j : J) (i : I) : ℝ :=
  u ⟨0,Match.cons i (default : Tape I 0),j⟩

theorem head_en {d : ℕ} (u : Joint I J (d+1) → ℝ) :
    ∑ j, en (headCoeff u j) ≤ en u := by
  rw [joint_en]
  refine le_trans ?_ (single_le_sum (fun n _ => sum_nonneg fun _ _ => en_nn _)
    (mem_univ (0 : Fin (d+1))))
  change _ ≤ ∑ w : Tape I 1, en (fun j => u ⟨0,w,j⟩)
  rw [Match.sum_cons]
  simp only [Fintype.sum_unique,en_sum,headCoeff]
  exact le_of_eq (sum_comm)

omit [Fintype X] in
theorem head_apply {d : ℕ} {A : Fin (d+1) → X → J → ℝ}
    (hA : ∀ n : Fin (d+1), n.val ≠ 0 → ∀ x, A n x = 0)
    (u : Joint I J (d+1) → ℝ) (x : X) :
    (tensor (d+1) θ z A *ᵥ u) x =
      (1/2:ℝ) * (A 0 x ⬝ᵥ fun j => z x ⬝ᵥ headCoeff u j) := by
  rw [tensor_mul,Fin.sum_univ_succ]
  have hn (n : Fin d) : A n.succ x = 0 := hA _ (by simp) x
  simp only [hn,zero_dotProduct,mul_zero,sum_const_zero,add_zero,Fin.val_zero,
    Nat.zero_add,amplitude,pow_one,pow_zero,mul_one]
  congr 1
  change (∑ w : Tape I 1, (∏ l, z x (w l)) * (A 0 x ⬝ᵥ fun j => u ⟨0,w,j⟩)) = _
  rw [Match.sum_cons]
  simp only [Fintype.sum_unique,Fin.prod_univ_succ,Finset.univ_eq_empty,
    prod_empty,mul_one,Match.cons_zero,dotProduct,headCoeff,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

end BandCost

open BandCost

theorem Cloud.first_cost (h : Cloud z D r θ) (hb : ∀ n x, en (B n x) ≤ 1)
    (h0 : ∀ n : Fin D, n.val ≠ 0 → ∀ x, B n x = 0) :
    Cost (tensor D θ z B) ((Fintype.card X : ℝ)/(4*r)) := by
  have hr := h.pos
  intro u
  cases D with
  | zero =>
    rw [en_sum]
    simp only [tensor_mul,univ_eq_empty,sum_empty,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    exact mul_nonneg (by positivity) (en_nn u)
  | succ d =>
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4*r)).mpr
    have ha : ∑ x, ((B 0 x) ⬝ᵥ fun j => z x ⬝ᵥ headCoeff u j)^2 ≤
        ∑ x, ∑ j, (z x ⬝ᵥ headCoeff u j)^2 := by
      refine sum_le_sum fun x _ => (Angle.cs _ _).trans ?_
      rw [← en_sum]
      exact mul_le_of_le_one_left (en_nn _) (hb 0 x)
    have hh := sum_le_sum (s := univ) (fun j _ => h.second (headCoeff u j))
    rw [← Finset.mul_sum,← Finset.mul_sum] at hh
    rw [sum_comm] at hh
    have hx := (mul_le_mul_of_nonneg_left ha hr.le).trans
      (hh.trans (mul_le_mul_of_nonneg_left (head_en u) (by positivity)))
    rw [en_sum]
    simp_rw [head_apply h0,mul_pow]
    rw [← Finset.mul_sum]
    linarith only [hx]

end LogRank.Vineyard
