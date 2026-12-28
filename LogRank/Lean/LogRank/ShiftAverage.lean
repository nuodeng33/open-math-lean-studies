module

public import LogRank.ShiftFrame

/-! Averaging the leverage inequality halves the dimension on centered subspaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable [Nonempty Y] {T : I → Y → Y} {U : Angle.Functions Y}

theorem average (ht : Uniform T) (w : Y → ℝ) :
    (∑ i, ∑ y, w (T i y)) = (Fintype.card I:ℝ) * ∑ z, w z := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card Y:ℝ) ≠ 0)
  rw [sum_comm,mul_sum]
  simp only [ht _ w,sum_const,card_univ,nsmul_eq_mul]

theorem orthogonal (ht : Uniform T) (hu : Centered U) (F : Angle.Frame U) :
    (∑ i, ∑ y, F.op y (T i y)) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  have hs := ht y (F.op.col y)
  rw [hu _ (F.member y),mul_zero] at hs
  have he (i : I) : F.op y (T i y) = F.op.col y (T i y) := by
    exact (congrArg (fun M : Matrix Y Y ℝ => M y (T i y)) F.trans).symm
  simp only [he]
  exact (mul_eq_zero.mp hs).resolve_left (by positivity)

theorem half_average (ht : Uniform T) (hu : Centered U) :
    2 * (∑ i, (finrank ℝ (fixed U (T i)):ℝ)) ≤
      (Fintype.card I:ℝ) * (finrank ℝ U:ℝ) := by
  obtain ⟨F⟩ := Angle.frameOfSpace U
  let Q := fun i => Classical.choice (Angle.frameOfSpace (fixed U (T i)))
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun y _ => fixed_lev F (T i) (Q i) y
  simp only [sum_add_distrib,← Finset.mul_sum] at hs
  rw [average ht F.lev,orthogonal ht hu F] at hs
  simp only [Angle.Frame.sum,sum_const,card_univ,nsmul_eq_mul] at hs
  linarith only [hs]

theorem halve [Nonempty I] (ht : Uniform T) (hu : Centered U) :
    ∃ i, 2 * finrank ℝ (fixed U (T i)) ≤ finrank ℝ U := by
  by_contra! h
  have he (i : I) : (finrank ℝ U:ℝ) < 2 * (finrank ℝ (fixed U (T i)):ℝ) :=
    by exact_mod_cast h i
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => he i)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
  exact hs.not_ge (half_average ht hu)

end LogRank.Translates
