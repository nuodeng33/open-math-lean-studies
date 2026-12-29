module

public import LogRank.RootSelectOptimal
public import LogRank.RootSelectBasis

/-! After selecting the common columns, each row can work on its own subset with its own corrections. -/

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
variable [Fintype U] {P : Matrix I U ℝ}

omit [Fintype U] in
theorem formula (z : Matrix Y I ℝ) (T : Finset Y) (y : Y) :
    weightedVec (roots (view z T)) (coeff z T y) = axis (view z T) *ᵥ z y := by
  funext i
  exact (weighted_mode z T y i).symm

def pays (z : Matrix Y I ℝ) (T : Finset Y) (P : Matrix I U ℝ)
    (s : ℝ) (v : Y → I → ℝ) (y : Y) :=
  RootPrice.price (roots (view z T)) P s (coeff z T y) (v y)

theorem compare (h : Good z t T) (ht : 0 < t) (hz : Positive z T)
    (hs : S ⊆ T) (hn : S.Nonempty) (hw : 0 < s) (P : Matrix I U ℝ) (v : Y → I → ℝ) :
    ∃ v' : Matrix ↥T I ℝ, cost (roots (view z T)) P s (data z T) v' ≤
      2 * Moment.avg S (pays z T P s v) +
      6 * value z T * (1 + log ((T.card:ℝ)/S.card)) / t := by
  obtain ⟨D,hd,he,hm⟩ := optimizer (roots_nn (view z T)) hw P
  choose w hw' using hm
  have hx (y : Y) : measure z T D y ≤ pays z T P s v y := by
    rw [measure,← formula]
    exact he _ _
  let V : Matrix ↥T I ℝ := Matrix.of fun y => w (coeff z T y)
  have hu : cost (roots (view z T)) P s (data z T) V = Moment.avg T (measure z T D) := by
    rw [cost,← restricted]
    apply PairLaw.eq_of
    intro y
    rw [measure,← formula]
    exact hw' (coeff z T y)
  refine ⟨V,hu.le.trans ?_⟩
  have hc := h.compare ht hz hs hn D hd
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Moment.avg_mono fun y _ => hx y) (by norm_num)) le_rfl)

end LogRank.RootSelect
