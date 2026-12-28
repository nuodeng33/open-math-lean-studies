module

public import LogRank.ChartPrecision

/-! An encoding from the row construction, independent of
the column and the mixing weight, controls the quadratic
contribution to every Jensen difference. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Corners
variable {x y : X}

def toll (r : ℕ) := 100000*height r^4

def cushion (p p' : Vec r) (t : ℝ) := 2*rate r*t*(1-t)*separation p p'

theorem small_payment (hh : ∀ j, |a x j-a y j| ≤ 3/resolution r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : cushion (a x) (a y) t ≤ t/16 := by
  have hv := mul_le_mul_of_nonneg_right (near_square hh)
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  unfold cushion
  linarith only [hv,sq_nonneg t]

theorem Chart.classes [Fintype X] (D : Chart F) :
    ∃ c : X → Fin (2^toll F.rank), ∀ x y, c x = c y →
      (∀ i, |D.row x i-D.row y i| ≤ 3/resolution F.rank) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, cushion (D.row x) (D.row y) t ≤ t/16 := by
  obtain ⟨c,hc⟩ := D.round (res_pos F.rank)
  let e : Fin (2^bits F.rank (resolution F.rank)) ↪ Fin (2^toll F.rank) :=
    Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (bits_small F.rank))
  refine ⟨e ∘ c,fun x y he => ?_⟩
  have hh := hc x y (e.injective he)
  exact ⟨hh,fun _ ht => small_payment hh ht⟩

end LogRank.Charts
