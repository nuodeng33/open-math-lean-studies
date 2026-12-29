module

public import LogRank.VolumeMoment

/-! Use actual square minors. Repeat indices contribute zero in ordered samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable {M : Matrix X Y ℝ} {L : ℝ}

def Minors (M : Matrix X Y ℝ) (L : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ M.rank → ∀ (x : Fin k ↪ X) (y : Fin k ↪ Y),
    |(M.submatrix x y).det| ≤ L^k

theorem Minors.all (h : Minors M L) (hl : 0 ≤ L) (hk : 0 < k) (hr : k ≤ M.rank)
    (x : Fin k → X) (y : Fin k → Y) :
    |(M.submatrix x y).det| ≤ L^k := by
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · exact h k hk hr ⟨x,hx⟩ ⟨y,hy⟩
    unfold Function.Injective at hy
    push Not at hy
    obtain ⟨i,j,he,hi⟩ := hy
    rw [det_zero_of_column_eq hi (by intro u; simp only [submatrix_apply,he]),abs_zero]
    positivity
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i,j,he,hi⟩ := hx
  rw [det_zero_of_row_eq hi (by funext z;simp only [submatrix_apply,he]),abs_zero]
  positivity

theorem Minors.restrict [Fintype Y] [Fintype J] (h : Minors M L) (x : I ↪ X) (y : J ↪ Y) :
    Minors (M.submatrix x y) L := by
  intro k hk hr l e
  exact h k hk (hr.trans (rank_submatrix_le _ _ _)) (l.trans x) (e.trans y)

variable [Fintype X] [Fintype Y]

def areaRoot (X Y : Type) [Fintype X] [Fintype Y] : ℝ :=
  √((Fintype.card X:ℝ)*Fintype.card Y)

theorem Minors.moments (h : Minors M L) (hl : 0 ≤ L) :
    Moments M (areaRoot X Y * L) := by
  intro k hk hr
  calc
    _ ≤ ∑ _ : Fin k → Y, ∑ _ : Fin k → X, (L^k)^2 := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro x _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.all hl hk hr x y) _
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow]
      rw [mul_pow,mul_pow,← pow_mul (areaRoot X Y),mul_comm k 2,pow_mul (areaRoot X Y),areaRoot,
        Real.sq_sqrt (by positivity),mul_pow]
      ring

end LogRank.Volume
