module

public import LogRank.MatchScaleStage

/-! The number of positions per hit enters only the initial rank cost.
All later steps use the same recursion for error and rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}


variable {X H L : Type} [Fintype X] [Fintype H] [Fintype L] [Nonempty X]
    {v : X → H → ℝ} {w : X → L → ℝ} {b : ℝ} {k : ℕ}

theorem descent (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hR : Room d e t) (ha : 0 < b)
    (hinit : Sketch (sideBySide v w (length d*p)) (b^(length d*p)) (1/2^p))
    (hs : ∀ j < k, Test v w d t (replication p j)) :
    Sketch (sideBySide v w (length d*replication p k))
      (quota (b^(spread d+1)) (t:ℝ) p k) (tolerance p k) := by
  induction k with
  | zero =>
    rw [quota_initial,show replication p 0 = p by simp [replication],tolerance,pow_zero,
      ← pow_mul, show (spread d+1)*(256*p)=length d*p by unfold length;ring]
    exact hinit
  | succ j ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have hp : 0 < (t:ℝ) := by exact_mod_cast hR.pos
    have hn := h0.next hv hw (hs j (by omega)) (quota_positive (by positivity) hp p j)
      (by positivity : 0 < 1/(t:ℝ)^replication p j)
    rw [quota_change _ _ _ _ hp] at hn
    rw [replication_add,Nat.mul_add]
    exact hn.enlarge (tolerance_step p j (by linarith only [hR.real]))

theorem missing (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hR : Room d e t) (hk : 0 < k) (hp : 5*k+3 ≤ p) (ha : 0 < b)
    (hinit : Sketch (sideBySide v w (length d*p)) (b^(length d*p)) (1/2^p))
    (hd : b^(length d) ≤ (t:ℝ)^(9*k)) :
    ∃ j < k, ¬Test v w d t (replication p j) := by
  by_contra! hs
  have hh := (descent hv hw hR ha hinit hs).lower (pair_unit hv hw)
  have hu : (b^(spread d+1))^256 ≤ (t:ℝ)^(9*k) := by
    rw [← pow_mul,Nat.mul_comm]
    exact hd
  have ht := quota_final (by linarith only [hR.real] : 8 ≤ (t:ℝ)) (by omega : 0 < p) hk hu
  linarith only [hh,ht,tolerance_final hp]

end LogRank.MatchScale
