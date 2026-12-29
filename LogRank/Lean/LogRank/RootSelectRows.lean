module

public import LogRank.RootSelectTransfer

/-! The row subsets need not intersect. No inverse power of their densities is paid. -/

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

variable [Fintype X] [Fintype U] [Fintype V]
  {P : X → Matrix I U ℝ} {Q : X → Matrix I V ℝ} {S₀ : X → Finset Y}

def small (z : Matrix Y I ℝ) (T : Finset Y) (P : Matrix I U ℝ)
    (s ε : ℝ) (S : Finset Y) : Prop :=
  ∃ v : Y → I → ℝ, Moment.avg S (pays z T P s v) ≤ ε * value z T

theorem row_recovery {P₀ : Matrix I U ℝ} (h : Good z t T) (ht : 0 < t) (hz : Positive z T)
    (hs : S ⊆ T) (hn : S.Nonempty) (he : T.card ≤ 2^n * S.card)
    (hw : 0 < s) (hsmall : small z T P₀ s ε S) :
    ∃ v' : Matrix ↥T I ℝ, cost (roots (view z T)) P₀ s (data z T) v' ≤
      (2 * ε + 6*(1+(n:ℝ))/t) * value z T := by
  obtain ⟨v,hv⟩ := hsmall
  obtain ⟨v',hv'⟩ := compare h ht hz hs hn hw P₀ v
  have hu := StatePick.log_scale (hn.mono hs).card_pos hn.card_pos he
  have hp := hz _ Subset.rfl (hn.mono hs)
  refine ⟨v',hv'.trans ?_⟩
  calc
    _ ≤ 2 * (ε * value z T) + 6 * value z T * (1+(n:ℝ))/t := by
      gcongr
    _ = _ := by ring

theorem rows_recovery [Nonempty X]
    (h : Good z t T) (ht : 0 < t) (hz : Positive z T) (hw : 0 < s)
    (hr : ∀ x, S₀ x ⊆ T ∧ (S₀ x).Nonempty ∧ T.card ≤ 2^n*(S₀ x).card)
    (hsmall : ∀ x, small z T (P x) s ε (S₀ x)) :
    ∃ v : X → Matrix ↥T I ℝ, soft (roots (view z T)) P s (data z T) v ≤
      (2 * ε + 6*(1+(n:ℝ))/t) * value z T := by
  choose v hv using fun x =>
    row_recovery h ht hz (hr x).1 (hr x).2.1 (hr x).2.2 hw (hsmall x)
  exact ⟨v,PairLaw.cap hv⟩

end LogRank.RootSelect
