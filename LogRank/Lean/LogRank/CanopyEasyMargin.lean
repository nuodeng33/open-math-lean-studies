module

public import LogRank.CanopyEasyBlocks
public import LogRank.MarginProtocol

/-! The sign margin gives a second communication bound linear in the inverse fit amplitude. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

omit [Fintype X] [Fintype Y] in
theorem margin (h : Canopy.Fit f U T c x y) (hc : c⁻¹ ≤ (b:ℝ)) :
    SignTest.Separates (block f U T) b := by
  let Z (i : U) (j : T) := x i ⬝ᵥ y j
  have hz : SignTest.Feasible Z := by
    refine ⟨H,inferInstance,fun i => x i,fun j => y j,?_,?_,rfl⟩
    · intro i
      exact (en_sum _).symm.trans_le (h.left i i.2)
    intro j
    exact (en_sum _).symm.trans_le (h.right j j.2)
  refine ⟨-Z,hz.neg,?_⟩
  intro i j
  have hmul : 1 ≤ b*c := by
    rw [← one_div,div_le_iff₀ h.pos] at hc
    exact hc
  change 1 ≤ (b:ℝ) * (Positive.sign (f i j) * (-(x i ⬝ᵥ y j)))
  rw [h.value _ i.2 _ j.2]
  cases he : f i j <;> simpa [Positive.sign,Paths.signed,he] using hmul

theorem area_count (hu : U.Nonempty) (ht : T.Nonempty)
    (hl : Canopy.loss U T ≤ M*log ((r:ℝ)+1)/2)
    (hM : 0 < M) (hr : log ((r:ℝ)+1) ≤ L) (ha : M*L ≤ a) :
    Fintype.card X * Fintype.card Y ≤ 2^a * (U.card*T.card) := by
  have hp := card_real hu
  have hq := card_real ht
  have hX := hp.trans_le (Nat.cast_le.mpr (card_le_univ U))
  have hY := hq.trans_le (Nat.cast_le.mpr (card_le_univ T))
  have hh : log (((Fintype.card X:ℝ) * Fintype.card Y) / ((U.card:ℝ)*T.card)) ≤
      log ((2:ℝ)^a) := by
    rw [← div_mul_div_comm,log_mul (div_pos hX hp).ne' (div_pos hY hq).ne',log_pow]
    unfold Canopy.loss at hl
    have h₂ : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [hl,mul_le_mul_of_nonneg_left hr hM.le,ha,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg a)]
  have h₁ := (Real.log_le_log_iff (by positivity) (by positivity)).mp hh
  exact_mod_cast (div_le_iff₀ (mul_pos hp hq)).mp h₁

theorem piece (h : Canopy.Fit f U T c x y)
    (hl : Canopy.loss U T ≤ M*log ((r:ℝ)+1)/2)
    (hM : 0 < M) (hr : log ((r:ℝ)+1) ≤ L) (ha : M*L ≤ a)
    (hc : c⁻¹ ≤ (b:ℝ)) : SignTest.Piece f b a :=
  ⟨U,T,area_count h.row h.col hl hM hr ha,margin h hc⟩

end LogRank.CanopyEasy
