module

public import LogRank.RootSelectGap

/-! Choose a genuine subset using its own spectral cost in the objective. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {z : Matrix Y I ℝ} {S T : Finset Y}

def value (z : Matrix Y I ℝ) (S : Finset Y) := level (view z S)
def score (z : Matrix Y I ℝ) (t : ℝ) (S : Finset Y) :=
  log S.card - t * log (value z S)

def Good (z : Matrix Y I ℝ) (t : ℝ) (S : Finset Y) : Prop :=
  ∀ T ⊆ S, T.Nonempty → score z t T ≤ score z t S

theorem choose (hS : S.Nonempty) (ht : 0 ≤ t) (hl : 0 < l)
    (hz : ∀ T ⊆ S, T.Nonempty → l ≤ value z T) :
    ∃ T ⊆ S, T.Nonempty ∧ Good z t T ∧
      log ((S.card:ℝ)/T.card) ≤ t * log (value z S/l) := by
  let U := S.powerset.filter fun V => V.Nonempty
  have hp : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hS⟩
  obtain ⟨T,h₀,h⟩ := exists_max_image U (score z t) ⟨S,hp⟩
  obtain ⟨ha,hT⟩ := mem_filter.mp h₀
  have hs := mem_powerset.mp ha
  refine ⟨T,hs,hT,fun W hw hn => h W (mem_filter.mpr
    ⟨mem_powerset.mpr (hw.trans hs),hn⟩),?_⟩
  have hx := hl.trans_le (hz _ Subset.rfl hS)
  rw [log_div (StatePick.card_pos hS).ne' (StatePick.card_pos hT).ne',log_div hx.ne' hl.ne']
  have hh := h S hp
  unfold score at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (log_le_log hl (hz T hs hT)) ht]

theorem Good.gain (h : Good z t T) (ht : 0 ≤ t)
    (hs : S ⊆ T) (hn : S.Nonempty) (htz : 0 < value z T) (hsz : 0 < value z S) :
    t*(value z T-value z S) ≤ value z T * log ((T.card:ℝ)/S.card) := by
  have hh := h S hs hn
  unfold score at hh
  have hu := log_le_sub_one_of_pos (div_pos hsz htz)
  rw [log_div hsz.ne' htz.ne'] at hu
  rw [log_div (StatePick.card_pos (hn.mono hs)).ne' (StatePick.card_pos hn).ne']
  have he := mul_le_mul_of_nonneg_left
    (show t*(1-value z S/value z T) ≤ log T.card - log S.card from
      by linarith only [hh,mul_le_mul_of_nonneg_left hu ht]) htz.le
  rw [← mul_assoc,mul_comm (value z T) t,mul_assoc,mul_sub,mul_div_cancel₀ _ htz.ne',mul_one] at he
  exact he

end LogRank.RootSelect
