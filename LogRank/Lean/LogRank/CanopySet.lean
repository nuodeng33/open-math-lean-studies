module

public import LogRank.CanopyDeck

/-! Keep one common set through both branches and the exceptional test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

def cost (U : Finset X) (K k : ℕ) : ℝ :=
  3^k * ((U.card:ℝ) * exp (-(K:ℝ)^6000))

theorem inter_loss {A B : Finset X} (ha : A ⊆ U) (hb : B ⊆ U) :
    (U.card:ℝ) - (A ∩ B).card ≤
      ((U.card:ℝ) - A.card) + ((U.card:ℝ) - B.card) := by
  have hh : A.card + B.card ≤ U.card + (A ∩ B).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card (union_subset ha hb)) _
  have hc : (A.card:ℝ) + B.card ≤ U.card + ((A ∩ B).card:ℝ) := by exact_mod_cast hh
  linarith only [hc]

theorem both_cost {A B : Finset X} (ha : A ⊆ U) (hb : B ⊆ U)
    (ca : (U.card:ℝ) - A.card ≤ cost U K m)
    (cb : (U.card:ℝ) - B.card ≤ cost U K m)
    {P : X → Prop} [DecidablePred P]
    (hc : (∑ i ∈ U, if P i then (1:ℝ) else 0) <
      (U.card:ℝ) * exp (-(K:ℝ)^6000)) :
    (U.card:ℝ) - ((A ∩ B) ∩ (U.filter fun i => ¬ P i)).card ≤ cost U K (m+1) := by
  have h₁ := (inter_loss ha hb).trans (add_le_add ca cb)
  have h₂ := inter_loss (inter_subset_left.trans ha) (filter_subset (fun i => ¬ P i) U)
    (B := U.filter fun i => ¬ P i) (A := A ∩ B)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hc
  have hh : ((U.filter P).card:ℝ) + (U.filter fun i => ¬ P i).card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) P
  have h₃ : (U.card:ℝ) * exp (-(K:ℝ)^6000) ≤ cost U K m :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  rw [cost,pow_succ',mul_assoc]
  change _ ≤ 3 * cost U K m
  linarith only [h₁,h₂,hc,hh,h₃]

end LogRank.Canopy
