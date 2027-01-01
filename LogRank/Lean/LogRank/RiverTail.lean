module

public import LogRank.RiverUnit

/-! Uniform estimates for arbitrary orders and arbitrary contractions on the selected table itself. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def error (L b : ℝ) := exp (2-L*b^2/4)

theorem half_tail (h : Aligned f U T x y) (hp : Peak f L U T)
    (hl : 2 ≤ L) (hb : 0 < b) (hc : (Equinox.norm f U T)⁻¹ ≤ b) :
    Grove.SeparatedTail U (half x) b (U.card * error L b) := by
  have hh (i : X) (hi : i ∈ U) : en (half x i) ≤ 1 :=
    half_norm ((h.left_cap hp i hi).trans (by
      linarith only [div_le_one_of_le₀ hl hp.pos.le]))
  refine ⟨hh,fun i hi => ?_⟩
  have hD : Contractive (Grove.rowTest (half x i)) := by
    intro w
    rw [Grove.test_row]
    exact (Angle.cs _ _).trans (mul_le_of_le_one_right (Angle.nn _) (hh i hi))
  have ht := (h.measure hp hD (by positivity : 0 < b/√2)).1
  rw [half_mean h hi,div_pow,Real.sq_sqrt (by norm_num),
    show L*(b^2/2)/2 = L*b^2/4 by ring] at ht
  refine le_trans ?_ ht
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  rw [half_dot] at hj'
  refine mem_filter.mpr ⟨hj,?_⟩
  rw [half_test,← add_div]
  exact div_lt_div_of_pos_right (by linarith only [hc,hj']) (by positivity)

theorem all_orders (h : Tied f L U T x y) (hl : 2 ≤ L) (hb : 0 < b)
    (hc : (Equinox.norm f U T)⁻¹ ≤ b)
    {D : Matrix (Canopy.Deck H H m) (Canopy.Deck H H m) ℝ} (hD : Contractive D) :
    mixed U T (fun i => D *ᵥ lifted x (half x) m i) (lifted y (half y) m) ≤
      price (Equinox.norm f U T)⁻¹ b (error L b) m := by
  apply joint h hl (half_tail h.toAligned h.peak hl hb hc) _ hD
  apply half_tail h.toAligned.swap h.peak.swap hl hb
  rwa [swap_norm f U T]

end LogRank.River
