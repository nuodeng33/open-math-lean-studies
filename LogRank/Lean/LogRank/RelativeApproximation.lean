module

public import LogRank.PerturbedScore

/-! The positive family is separated from every matrix that
has a cheap relative potential, in entrywise relative error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

theorem Near.estimate (hg : Near (exampleTable m) G) (x y) :
    0 ≤ G x y ∧ G x y ≤ 2*exampleTable m x y := by
  have h := hg x y
  constructor <;> linarith only [h,le_abs_self (G x y-exampleTable m x y),
    neg_le_abs (G x y-exampleTable m x y)]

theorem Near.ceiling (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (x y) :
    G x y ≤ 1 := (hg.estimate x y).2.trans (by linarith [(example_range hm x y).2])

theorem Near.row (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (x) :
    avg (fair _) (G x) ∈ Set.Icc (0:ℝ) (2*baseMass m) := by
  have hv := avg_mono (fair_mass _) (fun y => (hg.estimate x y).2)
  simp only [exampleTable,Matrix.of_apply,avg_scale,shift_fair,baseMass_eq hm] at hv
  exact ⟨avg_nn (fair_mass _) (fun y => (hg.estimate x y).1),hv⟩

theorem Near.col (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (y) :
    avg (fair _) (fun x => G x y) ∈ Set.Icc (0:ℝ) (2*baseMass m) := by
  have hv := avg_mono (fair_mass _) (fun x => (hg.estimate x y).2)
  simp only [exampleTable,Matrix.of_apply,avg_scale,shift_fair_left,baseMass_eq hm] at hv
  exact ⟨avg_nn (fair_mass _) (fun x => (hg.estimate x y).1),hv⟩

theorem base_price (m n : ℕ) : 0 < baseMass m ∧ 0 ≤ log n-log (baseMass m) := by
  have hu : baseMass m ≤ 1 := by
    rw [baseMass, div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hl : 0 < baseMass m := by unfold baseMass; positivity
  have hh : 0 ≤ log n := by
    cases n with
    | zero => simp
    | succ k => exact log_nonneg (by exact_mod_cast Nat.succ_pos k)
  exact ⟨hl,sub_nonneg.mpr ((log_nonpos hl.le hu).trans hh)⟩

theorem robust_constraint {T : Potential (Bits (m^2)) (Bits (m^2))}
    (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (ht : Relative G n T) :
    (m:ℝ) ≤ 12*(2*(log n-log (baseMass m))+1) := by
  have hh := (test_large hm hg).trans (test_bound ht (base_price m n).1
    (base_price m n).2 (hg.row hm) (hg.col hm))
  have he : baseMass m = 3*weightOf m*m^2 := by
    rw [← baseMass_eq hm,Nat.cast_pow]
    ring
  nth_rw 1 [he] at hh
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply le_of_mul_le_mul_left _ (show 0 < weightOf m*m^2 from by
    have := weight_pos hm
    positivity)
  linarith only [hh]

theorem robust_width (hm : 1 ≤ m) (hg : Near (exampleTable m) G) (hn : Width G n) :
    (m:ℝ) ≤ 12*(2*(log n-log (baseMass m))+1) := by
  obtain ⟨_,ht⟩ := relative (hg.ceiling hm) hn
  exact robust_constraint hm hg ht

end LogRank.Saddle
