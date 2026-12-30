module

public import LogRank.ReadoutUpper
public import LogRank.LayersSharpCube

/-! A single table of the prescribed bit rank separates bounded-width real strategies from a short interactive protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

open Layers

theorem cube_distinct (r : ℕ) : Fintype.card (Set.range (cubeTable r)) = 2^r := by
  have hi : Function.Injective (cubeTable r) := by
    intro x y h
    funext j
    have hh := congrFun h (some j)
    exact (by decide : ∀ p q : ZMod 2, decide (p ≠ 0) = decide (q ≠ 0) → p = q)
      _ _ hh
  have he := Fintype.card_congr (Equiv.ofInjective (cubeTable r) hi)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at he
  exact he.symm

theorem cube_easy (r : ℕ) : detCommComplexity (cubeTable r) ≤ Nat.clog 2 (r+1) + 1 := by
  apply Computes.cost_le
  apply computes_column_count
  refine (Fintype.card_range_le _).trans ?_
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.le_pow_clog (by decide) _

theorem cube_gap (hk : 2*k ≤ r) : (r:ℝ)/4 ≤ gap (cubeTable r) (2^k) := by
  rw [gap,cube_distinct,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow]
  apply le_max_of_le_right
  have hs : 2*(k:ℝ) ≤ r := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    mul_le_mul_of_nonneg_left Signal.log_two_lb (by positivity : 0 ≤ (r:ℝ))]

theorem cube_competition (ha : 16 ≤ a) (hb : 2 ≤ b) (hk : 2*k ≤ r)
    (hc : 1024 * a * log (b+1) < (r:ℝ) * log a) :
    let f := cubeTable r
    let D := profiles (Y := Option (Fin r)) (a := a) (b := b)
    (commMatrix f).rank = r ∧ detCommComplexity f ≤ Nat.clog 2 (r+1) + 1 ∧
      W_inf D (Mail.rows f) = 0 ∧ (1:ℝ)/4 < W D (Mail.rows f) (2^k) ∧
      (1:ℝ)/4 < Gamma D (Mail.rows f) := by
  have hl := log_nonneg (by linarith : 1 ≤ b+1)
  have ha' : 0 < a := by linarith
  have hn : 0 < (r:ℝ) := by
    by_contra! h
    exact hc.not_ge (le_trans (mul_nonpos_of_nonpos_of_nonneg h
      (log_nonneg (by linarith))) (by positivity))
  refine ⟨cube_rank r,cube_easy r,competition _ ha hb
    (Nat.one_le_pow k 2 (by decide)) ?_ (by norm_num)⟩
  rw [cube_rank]
  apply lt_of_lt_of_le (b := (((1:ℝ)/2-1/4)*((r:ℝ)/4))^2 * log a)
  · linarith only [mul_lt_mul_of_pos_left hc hn]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (cube_gap hk) (by norm_num)) _) (log_nonneg (by linarith))

end LogRank.Readout
