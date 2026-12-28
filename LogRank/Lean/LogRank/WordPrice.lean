module

public import LogRank.WordScore

/-! The sum of the mixed tests over all coordinates is
controlled by the average endpoint fee. -/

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

theorem assess_le (ht : Relative F n T)
    (hp : ∀ x, Mass (P x)) (hq : ∀ y, Mass (Q y)) : assess F P Q ≤ gap T P Q := by
  induction d with
  | zero =>
    rw [gap_zero]
    simp [assess,hits,avg]
  | succ d ih =>
    rw [assess_head,gap_head]
    exact add_le_add (avg_mono (fair_mass _) fun i =>
      ih (P := prefixAt P i) (fun x => hp (Fin.cons i x)) (suff_mass hq))
      (avg_mono (fair_mass _) fun y => assessOne_le ht (init_mass hp)
        (Q := fun j => prefixAt Q j y) (fun j => hq (Fin.cons j y)))

theorem price_floor (he : 0 < a) (hz : 0 ≤ b) (ht : b ≤ 2*a)
    (h : 0 ≤ log n - log a) :
    priceAt n b ≤ 2*a*(2*(log n-log a)+1) := by
  unfold priceAt
  nlinarith only [Signal.portion hz he,hz,mul_le_mul_of_nonneg_right ht h]

def test (F : Matrix (Bits d) (Bits d) ℝ) :=
  avg (fair _) fun x => avg (fair _) fun y => (-hits x y)*F x y

variable {G : Matrix (Bits d) (Bits d) ℝ}

theorem test_bound {T : Potential (Bits d) (Bits d)}
    (ht : Relative G n T) (he : 0 < a) (hl : 0 ≤ log n - log a)
    (hx : ∀ x, avg (fair _) (G x) ∈ Set.Icc (0:ℝ) (2*a))
    (hy : ∀ y, avg (fair _) (fun x => G x y) ∈ Set.Icc (0:ℝ) (2*a)) :
    test G ≤ 4*a*(2*(log n-log a)+1) := by
  have h₁ (x) := (abs_le.mp (ht.bound _ _ (point_mass x)
    (mass_mix (fair_mass _) point_mass))).2
  have h₂ (y) := (abs_le.mp (ht.bound _ _ (mass_mix (fair_mass _) point_mass)
    (point_mass y))).1
  simp only [mix_right,mix_left,pair_point] at h₁ h₂
  have hu := avg_mono (fair_mass _) (fun x =>
    (h₁ x).trans (price_floor he (hx x).1 (hx x).2 hl))
  have hv := avg_mono (fair_mass _) (fun y =>
    (neg_le_neg (price_floor he (hy y).1 (hy y).2 hl)).trans (h₂ y))
  rw [avg_const (fair_mass _)] at hu hv
  have hh := (assess_le ht point_mass point_mass).trans (sub_le_sub hu hv)
  simp only [assess,pair_point] at hh
  exact hh.trans_eq (by ring)

end LogRank.Saddle
