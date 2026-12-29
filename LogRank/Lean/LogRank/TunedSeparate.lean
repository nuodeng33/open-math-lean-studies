module

public import LogRank.GradeEnd

/-! Keep the retention, coefficient and row bounds separate through the final mask construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

variable [Fintype X] [Fintype Y] [Fintype Z] {z : X → Z → ℝ} {U : X → Finset Y}

theorem retention [Nonempty Y] (hb : 2 ≤ b) (hj : j ≤ b)
    (ht : Counts b j (fun _ => univ) U) :
    Fintype.card X * Fintype.card Y ≤ 2^(b^1029) * ∑ x, (U x).card := by
  rw [← smul_eq_mul,← card_univ,← sum_const,mul_sum]
  apply sum_le_sum
  intro i _
  have h₀ := (ht i).2.2
  rw [card_univ] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ b by exact_mod_cast hj)
    (by positivity : (0:ℝ) ≤ (b:ℝ)^1027)).trans_eq (pow_succ' _ 1027).symm
  have hv : 0 < (Fintype.card Y : ℝ) := by positivity
  have hu : (0:ℝ) < (U i).card := by exact_mod_cast (ht.pos i).card_pos
  have he := h₀.trans (h₁.trans (budget_log hb (by decide : 1028+1 ≤ 1029)))
  rw [Real.log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hu] at he
  exact_mod_cast he

omit [Fintype X] [Fintype Y] in
theorem mask_bound [Fintype V] {x : X} {y : Y} (h : Represents f z b 10 k x y)
    (e : Z ≃ V) (hb : 2 ≤ b) (hf : k ≤ b) :
    Angle.Cheap (b^22) f (relabel e ((b:ℝ) • z)) x y := by
  have hp := b_pos hb
  have hh : (k:ℝ) ≤ (b:ℝ)^2 :=
    (show (k:ℝ) ≤ b by exact_mod_cast hf).trans (le_self_pow₀ (b_one hb) (by decide))
  obtain ⟨v,_,he,hv⟩ := h
  let u := maskFor (Paths.signed f x y) v
  refine ⟨k+1,place (codeWord e k) (pay (damp Z k (b:ℝ) *ᵥ u)),?_,?_,?_⟩
  · rw [← en,en_place,Nat.cast_pow]
    apply (pay_damp_cost hp hh u).trans (((mask_cost (sign_one f x y) v).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))).trans ?_)
    have h₂ : (4:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hb 2
    rw [← pow_mul,show 22=10*2+2 by decide,pow_add]
    linarith only [one_le_pow₀ (b_one hb) (n := 10*2),
      mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (b:ℝ)^(10*2))]
  · unfold u
    rw [damp_exact_feature e hp.ne',mask_value (hv x),ite_eq_left rfl]
  intro i hi
  unfold u
  rw [damp_exact_feature e hp.ne',mask_value (hv i),ite_eq_right hi]

end LogRank.Tuned
