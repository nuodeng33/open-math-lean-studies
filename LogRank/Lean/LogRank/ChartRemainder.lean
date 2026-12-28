module

public import LogRank.EnergyClasses

/-! Remove the exact quadratic term before comparing the
remaining Jensen differences. This subtraction need not
preserve the original payment bound. -/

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

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {b : Bool} {T : Potential X Y}

def Chart.cost (D : Chart F) := inside D.row D.col

def Chart.remainder (D : Chart F) : Potential X Y :=
  fun p q => D.cost p q - 2*rate F.rank * size (center p D.row)

theorem size_mix (p q : Vec r) (t : ℝ) :
    (1-t)*size p+t*size q-size (bar t p q) = t*(1-t)*separation p q := by
  unfold size separation
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold bar;ring

theorem row_split (D : Chart F) (x x' : X) (y : Y) (t : ℝ) :
    rowGap D.cost t x x' y =
      rowGap D.remainder t x x' y + cushion (D.row x) (D.row x') t := by
  have he : center (chord t x x') D.row = bar t (D.row x) (D.row x') :=
    funext fun _ => avg_chord _ _ _ _
  simp only [rowGap,Chart.remainder,point_center,he,cushion]
  linarith only [congrArg (fun x => 2*rate F.rank*x) (size_mix (D.row x) (D.row x') t)]

theorem col_split (D : Chart F) (x : X) (y y' : Y) (t : ℝ) :
    colGap D.cost t x y y' = colGap D.remainder t x y y' := by
  unfold colGap Chart.remainder
  ring

theorem remainder_nonneg (D : Chart F) (hf : ∀ x y, |F x y| ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (x x' : X) (y : Y) :
    0 ≤ rowGap D.remainder t x x' y := by
  have ha (x) : Good (Saddle.polar D.row) (D.row x) := ⟨D.small x,fun _ h => h.2 x⟩
  have hv := half_polar (D.polar hf y)
  have hh : cushion (D.row x) (D.row x') t ≤ rowGap D.cost t x x' y := by
    simp only [rowGap,Chart.cost,inside,chord_center,point_center]
    exact big_gap (ha x) (ha x') hv hv.1 ht
  rw [row_split] at hh
  exact le_of_add_le_add_right (by simpa only [zero_add] using hh)

theorem Chart.ready (D : Chart (bitMatrix f)) :
    Ready f D.cost (64*scale (bitMatrix f).rank) ∧ Invariant (bitMatrix f) D.cost := by
  have hf (x y) : |bitMatrix f x y| ≤ 1 := by cases h : f x y <;> simp [h]
  have hv := D.polar hf
  have hc := inside_controls D.small hv D.value
  refine ⟨⟨hc,fun b z hz hs => ?_⟩,inside_invariant D.value⟩
  have hh := hs.trans (step_range _).2
  have ht : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.le,by linarith⟩
  exact ⟨hz,by linarith,by_controls (other hc b) ht,
    fun x x' y _ _ => (row_inside D.small hv ht x x' y).trans (endpoint_bound hs),
    fun x y y' _ _ => (col_inside D.small hv ht x y y').trans (endpoint_bound hs)⟩

end LogRank.Charts
