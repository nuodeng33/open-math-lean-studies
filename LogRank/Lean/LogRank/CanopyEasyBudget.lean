module

public import LogRank.CanopyEasyReal
public import LogRank.CanopyRank

/-! Convert natural logarithms of relative losses into binary subtable guarantees. -/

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

structure Budget (M L G : ℝ) (a b r : ℕ) : Prop where
  pos : 0 < M
  base : 16 ≤ L
  rank : log ((r:ℝ)+1) ≤ L
  left : M*L + 2^53*L^4*G ≤ a
  right : M*L + 2^11*L ≤ b

omit [Fintype X] in
theorem count_two (hn : U.Nonempty) (hv : V.Nonempty)
    (h : 2 * log ((U.card:ℝ)/V.card) ≤ a) : U.card ≤ 2^a * V.card := by
  have hd : (U.card:ℝ)/V.card ≤ (2:ℝ)^a := by
    apply (Real.log_le_log_iff (div_pos (card_real hn) (card_real hv)) (by positivity)).mp
    rw [log_pow]
    have hb : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [h,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg a)]
  have hm := (div_le_iff₀ (card_real hv)).mp hd
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_pow,← Nat.cast_mul] at hm
  exact Nat.cast_le.mp hm

theorem count_full (hn : U.Nonempty) (hv : V.Nonempty)
    (h : log ((Fintype.card X:ℝ)/U.card) ≤ M*L/2)
    {B : ℝ} (hb : log ((U.card:ℝ)/V.card) ≤ B) (ha : M*L+2*B ≤ a) :
    Fintype.card X ≤ 2^a * V.card := by
  have hp := card_real hn
  have hX := hp.trans_le (Nat.cast_le.mpr (card_le_univ U))
  have hh : 2 * log (((univ : Finset X).card:ℝ)/V.card) ≤ a := by
    rw [card_univ,Real.log_div hX.ne' (card_real hv).ne']
    rw [Real.log_div hX.ne' hp.ne'] at h
    rw [Real.log_div hp.ne' (card_real hv).ne'] at hb
    linarith only [h,hb,ha]
  simpa only [card_univ] using count_two (hn.mono (subset_univ _)) hv hh

theorem local_cost (hn : U.Nonempty) (hm : T.Nonempty)
    (h : Canopy.loss U T ≤ M*log ((r:ℝ)+1)/2) (hM : 0 < M)
    (hr : log ((r:ℝ)+1) ≤ L) :
    log ((Fintype.card X:ℝ)/U.card) ≤ M*L/2 ∧
    log ((Fintype.card Y:ℝ)/T.card) ≤ M*L/2 := by
  unfold Canopy.loss at h
  have hn' := Real.log_nonneg ((one_le_div (card_real hn)).mpr (Nat.cast_le.mpr (card_le_univ U)))
  have hm' := Real.log_nonneg ((one_le_div (card_real hm)).mpr (Nat.cast_le.mpr (card_le_univ T)))
  constructor <;> linarith only [h,hn',hm',mul_le_mul_of_nonneg_left hr hM.le]

end LogRank.CanopyEasy
