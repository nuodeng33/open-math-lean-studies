module

public import LogRank.GroveMass
public import LogRank.CanopyForce

/-! A single row of a dispersed list gives the correlation tail at every integer scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

def price (d t : ℕ) : ℝ := 512 * (d:ℝ)^2 * t

def rowTest (v : H → ℝ) : Matrix Unit H ℝ := Matrix.of fun _ => v

theorem test_row (v u : H → ℝ) :
    test (rowTest v) u = (u ⬝ᵥ v)^2 := by
  rw [dotProduct_comm u v]
  simp only [test, dotProduct, mulVec, rowTest, of_apply, Fintype.sum_unique, sq]

theorem mass_row (v : H → ℝ) : Angle.mass (rowTest v) = en v := by
  rw [mass_rows,Fintype.sum_unique]
  rfl

theorem separated (hd : 2 ≤ d) (ht : 0 < t)
    (hc : (8*(d:ℝ)^2)^2 * c^2 ≤ 1)
    (hx : ∀ i ∈ U, en (x i) ≤ 1) (h : Dispersed (price d t) c U x) :
    SeparatedTail U x (1/(d:ℝ)) (U.card * exp (-5*t)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  let δ := 1/(4*(d:ℝ)^2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  refine ⟨hx,fun i hi => ?_⟩
  have hr : Contractive (rowTest (x i)) := by
    intro v
    rw [test_row]
    exact (Angle.cs _ _).trans (mul_le_of_le_one_right (Angle.nn _) (hx _ hi))
  have hm : 4*c^2*Angle.mass (rowTest (x i)) ≤ δ^2 := by
    rw [mass_row]
    apply (mul_le_of_le_one_right (by positivity) (hx _ hi)).trans
    unfold δ
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
    linarith only [hc]
  refine le_trans ?_ ((h hδ hu _ hr hm).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [test_row]
    have hl := pow_lt_pow_left₀ hj' (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hl
    apply lt_of_eq_of_lt _ hl
    unfold δ
    field_simp
  · have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hz : price d t * (δ/16) = 8*t := by
      unfold δ price
      field_simp
      ring
    rw [hz]
    linarith only [ht']

end LogRank.Grove
