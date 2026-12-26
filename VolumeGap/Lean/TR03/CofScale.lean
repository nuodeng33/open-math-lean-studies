module

public import TR03.Cofactors
public import TR03.Reweight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

def vary (i : ι) (s : ℝ) (v : ι → ℝ) (j : ι) := if j = i then v i / s else v j

theorem norm_vary (i : ι) (v : ι → ℝ) (s : ℝ) :
    normSq (vary i s v) = normSq v + ((s^2)⁻¹-1) * v i^2 := by
  have he (j : ι) : vary i s v j ^ 2 = v j^2 +
      if j = i then ((s^2)⁻¹-1) * v i^2 else 0 := by
    by_cases h : j = i
    · subst j
      simp only [vary,ite_true,div_eq_mul_inv]
      ring
    simp [vary,h]
  rw [normSq,normSq]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem sum_reweight (f g : Finset ι → ℝ) (r : ℕ) (i : ι) (c s : ℝ)
    (he : ∀ C : Finset ι, C.card = r → g C = c * (if i ∈ C then s else 1) * f C) :
    (∑ C ∈ powersetCard r univ, g C ^ 2) =
      c^2 * ((∑ C ∈ powersetCard r univ, f C ^ 2) + (s^2-1) * part r i (fun C => f C^2)) := by
  rw [part,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun C hc => ?_
  rw [he C (mem_powersetCard.mp hc).2]
  by_cases hi : i ∈ C <;> simp only [hi,ite_true,ite_false] <;> ring

theorem form_reweight {c s : ℝ} (hs : 0 < s)
    (he : ∀ S : Finset ι, S.card = r + 1 →
      minor Q S = c * (if i ∈ S then s else 1) * minor P S)
    (v : ι → ℝ) (C : Finset ι) (hc : C.card = r) :
    form Q (vary i s v) C = c * (if i ∈ C then s else 1) * form P v C := by
  rw [form,form,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ C
  · simp [col,hj]
  rw [col,col,ite_eq_right hj,ite_eq_right hj,he _ (by rw [card_insert_of_notMem hj,hc])]
  by_cases h : j = i
  · subst j
    simp only [vary,ite_true,mem_insert_self,hj,ite_false]
    field_simp
  simp only [vary,h,ite_false,mem_insert,Ne.symm h,false_or]
  ring

theorem linear_vanish (x z : ℝ)
    (h : ∀ u : ℝ, 0 < 1+u → u*x ≤ u^2*z) : x = 0 := by
  by_contra hx
  let B := 1 + |x| + |z|
  have hp : 0 < B := by unfold B; positivity
  have hz : z < B := by unfold B; linarith only [le_abs_self z,abs_nonneg x]
  have he : 0 < 1 + x/B := by
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ hp]
    unfold B
    linarith only [neg_le_abs x,abs_nonneg z]
  have hu := h (x/B) he
  field_simp at hu
  nlinarith only [hu,mul_lt_mul_of_pos_left hz (sq_pos_of_ne_zero hx)]

end TR03.Cof
