module

public import LogRank.CanopyEasyBudget
public import LogRank.CanopySelect

/-! Either the selected representation is sufficiently dispersed at low price, or a large rectangle exists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

def Side (M G : ℝ) (r : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (U : Finset X) (T : Finset Y) (d : ℕ) (c : ℝ) (x : X → Fin d → ℝ)
    (y : Y → Fin d → ℝ), Canopy.Selection M f U T c x y ∧ d ≤ r+1 ∧
    (√((r:ℝ)+1))⁻¹ ≤ c ∧ Canopy.loss U T ≤ M * log ((r:ℝ)+1) / 2 ∧ G*c^2 < 1

theorem fixed_rectangle (h : Budget M L G a b r)
    (hf : (commMatrix f).rank ≤ r) (hfit : Canopy.Fit f U T c x y)
    (hl : Canopy.loss U T ≤ M * log ((r:ℝ)+1)/2) (hc : 1 ≤ G*c^2) :
    ∃ (V : Finset X) (W : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^a * V.card ∧ Fintype.card Y ≤ 2^b * W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = w := by
  obtain ⟨h₁,h₂⟩ := local_cost hfit.row hfit.col hl h.pos h.rank
  obtain ⟨V,_,W,_,w,hV,hW,hr,hc',hw⟩ := rectangle_real hfit hf h.base h.rank
  have hs : (c⁻¹)^2 ≤ G := by
    rw [inv_pow,← one_div,div_le_iff₀ (sq_pos_of_pos hfit.pos)]
    exact hc
  refine ⟨V,W,w,count_full hfit.row hV h₁ hr ?_,count_full hfit.col hW h₂ hc' ?_,hw⟩
  · apply le_trans _ h.left
    rw [rowLoss]
    linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ L^4 by positivity)]
  apply le_trans _ h.right
  rw [colLoss]
  exact le_of_eq (by ring)

theorem side_or_rectangle [Nonempty X] [Nonempty Y]
    (h : Budget M L G a b r) (hf : (commMatrix f).rank ≤ r) :
    Side M G r f ∨
    ∃ (V : Finset X) (W : Finset Y) (w : Bool),
      Fintype.card X ≤ 2^a * V.card ∧ Fintype.card Y ≤ 2^b * W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = w := by
  obtain ⟨U,T,d,c,x,y,hfit,hd,hc,hl⟩ := Canopy.select h.pos hf
  rcases lt_or_ge (G*c^2) 1 with hg|hg
  · exact Or.inl ⟨U,T,d,c,x,y,hfit,hd,hc,hl,hg⟩
  exact Or.inr (fixed_rectangle h hf hfit.toFit hl hg)

end LogRank.CanopyEasy
