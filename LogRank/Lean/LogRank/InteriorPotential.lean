module

public import LogRank.EndDifference

/-! Scaling both means by one half loses only a factor four in
the range and preserves the entire family of update inequalities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {a : X → Vec r} {v : Y → Vec r}

def inside (a : X → Vec r) (v : Y → Vec r) : Potential X Y :=
  fun p q => 4*U (polar a) (half (center p a)) (half (center q v))

theorem center_half [Fintype I] (w : I → ℝ) (P : I → Vec r) :
    center w (fun i => half (P i)) = half (center w P) := by
  ext j
  simp only [center,avg,half,sum_div,mul_div_assoc]

theorem gain_half [Fintype I] (w : I → ℝ) (P Q : I → Vec r) :
    gain w (fun i => half (P i)) (fun i => half (Q i)) = gain w P Q/4 := by
  simp only [gain,center_half,half_dot,dot_half,avg,← mul_div_assoc,← sum_div]
  ring

omit [DecidableEq X] [DecidableEq Y] in
theorem inside_controls (ha : ∀ x, unit (a x)) (hv : ∀ y, v y ∈ polar a)
    (he : ∀ x y, dot (a x) (v y) = F x y) :
    Controls F (64*scale r) (inside a v) := by
  constructor
  · intro p q hp hq
    have hu := range_U (half_good (polar_left ha hp))
      (half_unit (polar_right hv hq).1) (half_polar (polar_right hv hq))
    unfold inside
    constructor <;> linarith only [hu.1,hu.2]
  intro I _ w P Q hw hp hq
  have hh := shift_bound hw (fun i => half_good (polar_left ha (hp i)))
    (fun i => half_unit (polar_right hv (hq i)).1)
    (fun i => half_polar (polar_right hv (hq i)))
  simp only [gain_half,abs_div,center_half] at hh
  simp only [rewardAt,dot_pair he,regroup,inside,avg_scale]
  unfold gain at hh
  rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
  linarith only [hh]

omit [DecidableEq X] [DecidableEq Y] in
theorem inside_invariant {a : X → Vec F.rank} {v : Y → Vec F.rank}
    (he : ∀ x y, dot (a x) (v y) = F x y) : Invariant F (inside a v) := by
  intro p q p' q' hp hq
  unfold inside
  rw [row_same he hp,col_same he hq]

end LogRank.Corners
