module

public import LogRank.LensStage

/-! A direct section bound suffices for the norm-two matching obstruction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens

open Finset Real Matrix Jet Moment Compression
open scoped Classical

variable {d t e r : ℕ}
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {v : V → H → ℝ} {w : V → L → ℝ}

theorem split_tail
    (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * V.card) :
    (∑ i, ∑ j, if ¬ Frost.Split Q d t (v i) (w j) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * (V.card:ℝ)^2 := by
  have hs (i j : V) :
      (if ¬ Frost.Split Q d t (v i) (w j) then (1:ℝ) else 0) ≤
      (if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0) := by
    split
    · rename_i h
      have hh : 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) := by
        by_contra! hq
        exact h ⟨v i,0,(add_zero _).symm,(hv i).le,
          by simp only [en,zero_dotProduct]; positivity,hq⟩
      rw [ite_eq_left hh]
    split <;> norm_num
  rw [sum_comm]
  apply le_trans (sum_le_sum fun j _ => (sum_le_sum fun i _ => hs i j).trans (htail j))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A test in each fixed right direction may fail on an exponentially small section. -/
theorem no_tests (hs : Frost.Scale d e t) (hr : r ≤ t^e)
    (hV : V.Nonempty) (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    {B : V → Matrix H L ℝ} {c : V → Z → ℝ}
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hw : ∀ i, w i ⬝ᵥ w i = 1)
    (hl : ∀ i, B i *ᵥ w i = v i) (ha : ∀ i, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i, opLE (B i) 2)
    (hc : ∀ i, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i, flat (B i) = Qᵀ *ᵥ c i)
    (htail : ∀ j : V, (∑ i : V,
      if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * exp (-(t:ℝ)^(2*d+3)) * V.card) : False :=
  impossible hs hr hV hQ hm
    ⟨v, w, B, c, hv, hw, hl, ha, hb, hc, hf, split_tail hv htail⟩

end LogRank.Lens
