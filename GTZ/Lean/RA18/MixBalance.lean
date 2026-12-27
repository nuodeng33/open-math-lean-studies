module

public import RA18.MixSlope
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Every optimal relative law at a worst table must balance every label. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {p : Choice n r → ℝ} {t : ℝ}

theorem add_load (p : Choice n r → ℝ) (F : Table n r) :
    (∑ i, Loads F p i) = ∑ J, p J := by
  unfold Loads
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum]
  simp only [mass,← sum_div]
  change p J * (sq (F.f J) / sq (F.f J)) = _
  rw [div_self (pos_sq (F.nz J)).ne',mul_one]

theorem costs (V : Frame n r) (F : Table n r) (p : Choice n r → ℝ) (w : Fin n → ℝ) :
    Pay V F p - ∑ i, w i * Loads F p i =
      ∑ J, p J * (error V w (F.f J) / sq (F.f J)) := by
  simp only [Pay,output,Loads,mass,error,bill,sub_div,mul_sub,sum_sub_distrib,Finset.sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun J _ => sum_congr rfl fun j _ => by ring

theorem Works.tight (h : Works V (∑ i, w i) F p) (hw : ∀ i, 0 < w i)
    (hf : saddle V w F) (i : Fin n) : (∑ k, w k) * Loads F p i = Pay V F p := by
  have ht := sum_pos (s := univ) (fun j _ => hw j) ⟨i,mem_univ _⟩
  have he : Pay V F p ≤ ∑ k, w k * Loads F p k := by
    rw [← sub_nonpos,costs]
    exact sum_nonpos (fun J _ => mul_nonpos_of_nonneg_of_nonpos (h.1 J)
      (div_nonpos_of_nonpos_of_nonneg (hf J).1 (sq_nonnegative _)))
  apply le_antisymm (h.2.2 i)
  apply le_of_not_gt
  intro hi
  have hu : (∑ k, w k * ((∑ j, w j) * Loads F p k)) < ∑ k, w k * Pay V F p :=
    sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (h.2.2 k) (hw k).le)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left hi (hw i)⟩
  simp_rw [mul_left_comm (w _) (∑ j, w j)] at hu
  rw [← mul_sum,← sum_mul] at hu
  exact hu.not_ge (mul_le_mul_of_nonneg_left he ht.le)

theorem Works.detect (h : Works V (∑ i, w i) F p) (hw : ∀ i, 0 < w i)
    (hf : saddle V w F) (i : Fin n) : ∃ J, 0 < p J ∧ F.f J i ≠ 0 := by
  have ht := sum_pos (s := univ) (fun j _ => hw j) ⟨i,mem_univ _⟩
  have he (k) : Loads F p k = Loads F p i :=
    mul_left_cancel₀ ht.ne' ((h.tight hw hf k).trans (h.tight hw hf i).symm)
  by_contra! hn
  have hz : Loads F p i = 0 := by
    refine sum_eq_zero (fun J _ => ?_)
    rcases (h.1 J).eq_or_lt with hh|hh
    · rw [← hh,zero_mul]
    simp [mass,hn J hh]
  have hq := add_load p F
  rw [sum_congr rfl (fun j _ => (he j).trans hz),sum_const_zero] at hq
  exact h.2.1.ne hq

end RA18.Weight.Mixture
