module

public import LogRank.PairCutRow

/-! Bound the loss caused by making the projection on the opposite input. This is relative to the minority density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairCut

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment PairBlock
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] {f : X → Y → Bool} {w : Bool}
  {u : Matrix Y Z ℝ} {Q : X → Matrix Z Z ℝ}

theorem Cuts.each (h : Cuts f w p δ u Q) (hu : UnitRows u) (i : X) :
    mean (fun y => hit f w i y * test (1-Q i) (u y)) ≤
      2*δ^2*deg f w univ i + ind (good f w p δ)ᶜ i * deg f w univ i := by
  by_cases hi : i ∈ good f w p δ
  · rw [on_edges]
    have hh := mul_le_mul_of_nonneg_left (h.loss i hi) (deg_nn f w univ i)
    rw [mul_comm _ (2*δ^2)] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (ind_nn _ _) (deg_nn _ _ _ _)))
  rw [ind,ite_eq_left (mem_compl.mpr hi),one_mul]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by positivity) (deg_nn _ _ _ _)))
  exact PairLaw.mono fun y => mul_le_of_le_one_right (hit_nn _ _ _ _)
    (((h.proj i).rest.short _).trans (hu y))

theorem Cuts.total [Nonempty X] [Nonempty Y]
    (h : Cuts f w p δ u Q) (hf : Surface f w p δ n) (hu : UnitRows u) :
    mean (fun i => mean (fun y => hit f w i y * test (1-Q i) (u y))) ≤ 10*δ*p := by
  have hv := PairLaw.mono (h.each hu)
  rw [plus,times,show mean (deg f w univ) = p from hf.eq] at hv
  linarith only [hv,hf.edges,mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hf.tol.le (hf.small.trans (by norm_num))) hf.pos.le]

theorem retain [Nonempty X] [Nonempty Y] (hf : Surface f w p δ n)
    {v : Matrix X Z ℝ} (hv : Band v b μ ε n) :
    μ-4*δ ≤ mean (fun i => ind (good f w p δ) i*(v i ⬝ᵥ v i)) := by
  have hh : mean (fun i => v i ⬝ᵥ v i) ≤ mean (fun i =>
      ind (good f w p δ) i*(v i ⬝ᵥ v i)+ind (good f w p δ)ᶜ i) := by
    apply PairLaw.mono
    intro i
    by_cases hi : i ∈ good f w p δ
    · simp [ind,hi]
    simpa [ind,hi] using hv.unit i
  rw [plus,chance] at hh
  linarith only [hh,hf.few,hv.energy]

end LogRank.PairCut
