module

public import LogRank.PeriodCompare

/-! Average over a subgroup compared with the largest coset density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

def sectionAt (B : Finset G) (H : AddSubgroup G) (t : G) :=
  B.filter fun b => t+b ∈ H

theorem fiber_sum (hG : Spread.Binary G) (B : Finset G) (H : AddSubgroup G) (f : G → ℝ) :
    ∑ h ∈ points H, ∑ b ∈ B, f (h+b) =
      ∑ t, (↑(sectionAt B H t).card:ℝ) * f t := by
  have e (t : G) : (↑(sectionAt B H t).card:ℝ) * f t =
      ∑ b ∈ B, if t+b ∈ H then f t else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [e]
  rw [sum_comm,sum_comm (s := univ) (t := B)]
  apply sum_congr rfl
  intro b _
  rw [← Equiv.sum_comp (Equiv.addRight b)]
  simp only [Equiv.coe_addRight,add_assoc,hG b,add_zero]
  rw [points,sum_filter]

theorem subgroup_mean (hG : Spread.Binary G) {B : Finset G} (hb : B.Nonempty)
    (hd : ∀ t, Fintype.card G * (sectionAt B H t).card ≤ 2 * B.card * (points H).card)
    {f : G → ℝ} (hn : ∀ x, 0 ≤ f x) :
    avg (points H) (fun h => avg B (fun b => f (h+b))) ≤ 2 * avg univ f := by
  have h₁ := card_real hb
  have h₂ := card_real (has_zero H)
  have h₃ : (0:ℝ) < Fintype.card G := by positivity
  have hh (t : G) : (Fintype.card G:ℝ) * ((sectionAt B H t).card * f t) ≤
      (2 * (B.card:ℝ) * (points H).card) * f t := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd t) (hn t)
  have hl := sum_le_sum (s := univ) fun t _ => hh t
  rw [← Finset.mul_sum,← Finset.mul_sum,← fiber_sum hG] at hl
  simp only [avg,← Finset.sum_div,card_univ]
  field_simp
  linarith only [hl]

omit [Fintype G] in
theorem walk_shift (S U : Finset G) (F : G → Matrix J J ℝ)
    (v : G → J → ℝ) (hu : U.Nonempty) (c : ℝ)
    (h : ∀ a, read S v F a ≤ c) (n : ℕ) (a : G) :
    read S v (walk U n F) a ≤ c := by
  induction n generalizing a with
  | zero => exact h a
  | succ n ih =>
    rw [walk,smooth_read]
    exact avg_le hu (fun z _ => ih _)

end LogRank.Periods
