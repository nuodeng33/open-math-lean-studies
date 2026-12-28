module

public import LogRank.CoordinateCode

/-! A chart uses genuine rows on the second side. The
coordinates of the first side have bounded minors of all sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

variable [Fintype X] [Fintype Y]

structure Chart (F : Matrix X Y ℝ) where
  row : X → Vec F.rank
  labels : Fin F.rank → X
  small : ∀ x, unit (row x)
  bounded : Bounded row
  value : ∀ x y, dot (row x) (fun i => F (labels i) y) = F x y

def Chart.col (D : Chart F) (y : Y) : Vec F.rank := fun i => F (D.labels i) y

omit [Fintype X] [Fintype Y] in
theorem Chart.polar (D : Chart F) (hf : ∀ x y, |F x y| ≤ 1) (y : Y) :
    D.col y ∈ Saddle.polar D.row :=
  ⟨fun i => hf (D.labels i) y,fun x => (D.value x y).symm ▸ hf x y⟩

theorem chart (F : Matrix X Y ℝ) : Nonempty (Chart F) := by
  obtain ⟨c,s,he,hp,hm⟩ := Scores.largest F
  let B := F.submatrix s c
  let xrow (x : X) (j : Fin F.rank) := F x (c j)
  let a (x : X) (i : Fin F.rank) := (B.updateRow i (xrow x)).det / B.det
  have hh (x y) : dot (a x) (fun i => F (s i) y) = F x y := by
    obtain ⟨L,hL⟩ := Scores.column_read F c he y
    have hx : L (xrow x) = F x y := hL _
    have hv i : L (B i) = F (s i) y := hL _
    have hu := Scores.cramer_sum B (xrow x) L
    simp only [hx,hv] at hu
    unfold dot a
    simp only [div_mul_eq_mul_div,← sum_div,← hu]
    exact mul_div_cancel_left₀ _ (abs_pos.mp hp)
  have hb := minor_of_basis s c (fun y i => F (s i) y) hh (fun _ _ => rfl) hp hm
  refine ⟨⟨a,s,?_,hb,hh⟩⟩
  intro x i
  have hu : B.updateRow i (xrow x) = F.submatrix (Function.update s i x) c := by
    ext l j
    by_cases h : l=i <;> simp [B,xrow,Matrix.updateRow_apply,h]
  unfold a
  rw [abs_div,hu]
  exact div_le_one_of_le₀ (hm _) hp.le

omit [Fintype Y] in
theorem Chart.round (D : Chart F) (hk : 0 < k) :
    ∃ c : X → Fin (2^bits F.rank k),
      ∀ x x', c x = c x' → ∀ i, |D.row x i-D.row x' i| ≤ 3/k :=
  encode D.bounded D.small hk

end LogRank.Charts
