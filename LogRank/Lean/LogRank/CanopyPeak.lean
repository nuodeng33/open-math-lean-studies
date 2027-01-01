module

public import LogRank.CanopyOffer

/-! Select the row and column sets at once, allowing competing presentations of any finite dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

def bids (f : X → Y → Bool) (L : ℝ) : Set ℝ :=
  {t | ∃ (J : Type) (_ : Fintype J) (U : Finset X) (T : Finset Y) (c : ℝ)
    (x : X → J → ℝ) (y : Y → J → ℝ), Fit f U T c x y ∧ score L c U T = t}

variable [Fintype X] [Fintype Y]

theorem Fit.cap (h : Fit f U T c x y) (hl : 0 ≤ L) :
    score L c U T ≤ log (Fintype.card X) + log (Fintype.card Y) := by
  have hu := log_le_log (card_real h.row)
    (Nat.cast_le.mpr (card_le_univ U))
  have ht := log_le_log (card_real h.col)
    (Nat.cast_le.mpr (card_le_univ T))
  have hh := mul_nonpos_of_nonneg_of_nonpos hl (log_nonpos h.pos.le h.one)
  unfold score
  linarith only [hu,ht,hh]

theorem bounded (f : X → Y → Bool) (hl : 0 ≤ L) : BddAbove (bids f L) := by
  refine ⟨log (Fintype.card X) + log (Fintype.card Y),?_⟩
  rintro t ⟨J,_,U,T,c,x,y,h,rfl⟩
  exact h.cap hl

theorem Fit.bid (h : Fit f U T c x y) (hl : 0 ≤ L) : score L c U T ≤ sSup (bids f L) :=
  le_csSup (bounded f hl) ⟨H,inferInstance,U,T,c,x,y,h,rfl⟩

theorem attain (h₀ : Fit f U T c x y) (hl : 0 ≤ L) :
    ∃ (J : Type) (_ : Fintype J) (V : Finset X) (W : Finset Y) (d : ℝ)
      (x' : X → J → ℝ) (y' : Y → J → ℝ),
      Fit f V W d x' y' ∧ Stable f L d V W ∧ score L c U T ≤ score L d V W := by
  have hn : (bids f L).Nonempty := ⟨_,H,inferInstance,U,T,c,x,y,h₀,rfl⟩
  obtain ⟨_,⟨J,hJ,V,W,d,x',y',h,rfl⟩,hm⟩ :=
    exists_lt_of_lt_csSup hn (sub_lt_self _ zero_lt_one)
  rcases le_total (score L c U T) (score L d V W) with he|he
  · refine ⟨J,hJ,V,W,d,x',y',h,?_,he⟩
    intro I _ U' T' c' a b hab
    exact (hab.bid hl).trans (by linarith only [hm])
  refine ⟨H,inferInstance,U,T,c,x,y,h₀,?_,le_rfl⟩
  intro I _ U' T' c' a b hab
  exact (hab.bid hl).trans (by linarith only [hm,he])

end LogRank.Canopy
