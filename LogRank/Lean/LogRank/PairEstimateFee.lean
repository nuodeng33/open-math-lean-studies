module

public import LogRank.PairEstimateSparse

/-! Averaging the two incidence factors before estimating pays the square of the minority density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairEstimate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle hiding restrictTo tiny
open Real Moment JointPick PairLaw PairBand PairMoment PairBlock PairCut
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}
variable [Fintype I] {v : Matrix X I ℝ} {P : Y → Matrix I I ℝ}

variable [Nonempty X] [Nonempty Y] {i x : X} {y : Y}

omit [Nonempty Y] in
theorem middle (h : LocalCuts (Function.swap f) w p δ b v P)
    (hf : Surface f w p δ n) (hv : Band v b μ (δ^2) n) (x : X) (y : Y) :
    mean (fun i => fee f w v P i x y) ≤ hit f w x y * (4*b*p) := by
  by_cases hy : y ∈ good (Function.swap f) w p δ
  · have hc := short_row h hf.swap hv.pos.le hy
      (g := hit (Function.swap f) w y) (fun _ => le_rfl) (v x)
    have hl : mean (fun i => fee f w v P i x y) =
        hit f w x y * mean (fun i => hit (Function.swap f) w y i *
          (v x ⬝ᵥ P y *ᵥ v i)^2) := by
      rw [← times]
      apply eq_of
      intro i
      rw [fee,dotProduct_comm (restrictTo P v y i),restrictTo,projected (h.proj y)]
      change hit f w i y * hit f w x y * _ = hit f w x y * (hit f w i y * _)
      ring
    rw [hl]
    exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num) hv.pos.le) hf.pos.le) (hv.unit x))) (hit_nn _ _ _ _)
  have hz : ∀ i, fee f w v P i x y = 0 := fun i => by
    unfold fee
    rw [restrictTo,projected (h.proj y),h.zero y hy,zero_mulVec,dotProduct_zero,zero_pow
      (by decide : 2 ≠ 0),mul_zero]
  simp only [hz,PairLaw.const]
  exact mul_nonneg (hit_nn _ _ _ _) (mul_nonneg (mul_nonneg (by norm_num) hv.pos.le) hf.pos.le)

omit [Nonempty Y] in
theorem fee_sum (h : LocalCuts (Function.swap f) w p δ b v P)
    (hf : Surface f w p δ n) (hv : Band v b μ (δ^2) n) :
    mean (fun x => mean (fun i => mean (fee f w v P i x))) ≤ 4*b*p^2 := by
  have hh (x : X) : mean (fun i => mean (fee f w v P i x)) ≤
      deg f w univ x * (4*b*p) := by
    rw [PairLaw.flip]
    apply (PairLaw.mono (middle h hf hv x)).trans_eq
    rw [times']
    rfl
  apply (PairLaw.mono hh).trans_eq
  rw [times',show mean (deg f w univ) = p from hf.eq]
  ring

end LogRank.PairEstimate
