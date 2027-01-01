module

public import LogRank.EquinoxValue

/-! Choose the best normalized nuclear norm at a logarithmic area price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment

def score (f : X → Y → Bool) (L : ℝ) (U : Finset X) (T : Finset Y) : ℝ :=
  log U.card + log T.card - L * log (norm f U T)

structure Peak (f : X → Y → Bool) (L : ℝ) (U : Finset X) (T : Finset Y) : Prop where
  pos : 0 < L
  row : U.Nonempty
  col : T.Nonempty
  optimal : ∀ (V : Finset X) (W : Finset Y), V.Nonempty → W.Nonempty →
    score f L V W ≤ score f L U T

theorem peak [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (hl : 0 < L) : ∃ U T, Peak f L U T := by
  let s := (univ : Finset (Finset X × Finset Y)).filter
    fun p => p.1.Nonempty ∧ p.2.Nonempty
  have hs : s.Nonempty := ⟨(univ,univ),mem_filter.mpr
    ⟨mem_univ _,univ_nonempty,univ_nonempty⟩⟩
  obtain ⟨⟨U,T⟩,h,hmax⟩ := exists_max_image s (fun p => score f L p.1 p.2) hs
  have hp := (mem_filter.mp h).2
  exact ⟨U,T,hl,hp.1,hp.2,fun V W hv hw =>
    hmax (V,W) (mem_filter.mpr ⟨mem_univ _,hv,hw⟩)⟩

theorem Peak.swap (h : Peak f L U T) :
    Peak (fun j i => f i j) L T U := by
  refine ⟨h.pos,h.col,h.row,?_⟩
  intro W V hw hv
  rw [score,score,swap_norm f V W,swap_norm f U T,add_comm (log W.card),add_comm (log T.card)]
  exact h.optimal V W hv hw

def penalty (U V : Finset X) (T W : Finset Y) :=
  log ((U.card:ℝ) / V.card) + log ((T.card:ℝ) / W.card)

theorem Peak.compare (h : Peak f L U T) (hv : V.Nonempty) (hw : W.Nonempty) :
    -(penalty U V T W) ≤ L * log (norm f V W / norm f U T) := by
  have hh := h.optimal V W hv hw
  rw [penalty,Real.log_div (card_real h.row).ne' (card_real hv).ne',
    Real.log_div (card_real h.col).ne' (card_real hw).ne',
    Real.log_div (norm_pos f hv hw).ne' (norm_pos f h.row h.col).ne']
  unfold score at hh
  linarith only [hh]

theorem Peak.loss [Fintype X] [Fintype Y] (h : Peak f L U T)
    (hf : (commMatrix f).rank ≤ r) :
    Canopy.loss U T ≤ L * (log ((r:ℝ)+1) / 2 - log (norm f U T)) := by
  have hx : Nonempty X := ⟨h.row.choose⟩
  have hy : Nonempty Y := ⟨h.col.choose⟩
  have h₁ := h.optimal univ univ univ_nonempty univ_nonempty
  have h₂ := log_le_log (norm_pos f univ_nonempty univ_nonempty)
    (norm_bound hf univ_nonempty univ_nonempty)
  rw [Real.log_sqrt (by positivity)] at h₂
  simp only [score,card_univ] at h₁
  rw [Canopy.loss,Real.log_div (by positivity) (card_real h.row).ne',
    Real.log_div (by positivity) (card_real h.col).ne']
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ h.pos.le]

end LogRank.Equinox
