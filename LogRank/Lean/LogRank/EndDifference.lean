module

public import LogRank.ValueOnChords

/-! The same rank price controls both endpoint differences,
linearly in the smaller mixing weight. -/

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

def back (z : ℝ) : ℝ := 2*z/(1+2*z)

theorem back_range (hz : 0 ≤ z) : back z ∈ Set.Icc (0:ℝ) 1 := by
  unfold back
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem back_bar (hz : 0 ≤ z) (p p' : Vec r) :
    bar (back z) (bar z (half p) (half p')) (beyond p p') = half p := by
  ext i
  unfold bar back half beyond
  field_simp
  ring

theorem back_bound (hz : 0 ≤ z) {x y u B W : ℝ}
    (h : x ≤ (1-back z)*W + back z*u)
    (hu : u ≤ x+B) (hy : y ≤ x+B) :
    (1-z)*x+z*y-W ≤ 3*z*B := by
  have hd : 0 < 1+2*z := by positivity
  rw [back,show 1-2*z/(1+2*z) = 1/(1+2*z) by field_simp; ring,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hd] at h
  linarith only [h,mul_le_mul_of_nonneg_left hu hz,mul_le_mul_of_nonneg_left hy hz]

theorem cap_difference {u v c : ℝ} (hu : u ∈ Set.Icc (0:ℝ) c) (hv : v ∈ Set.Icc (0:ℝ) c) :
    u ≤ v+c := hu.2.trans (le_add_of_nonneg_left hv.1)

theorem row_lipschitz (hp : Good L p) (hp' : Good L p') (hq : q ∈ L) (hu : unit q)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (1-z)*U L (half p) q + z*U L (half p') q - U L (bar z (half p) (half p')) q ≤
      3*z*(16*scale r) := by
  have ht := row_convex (bar_good (half_good hp) (half_good hp') hz)
    (beyond_good hp hp') hq hu (back_range hz.1)
  rw [back_bar hz.1] at ht
  have hh := range_U (half_good hp) hu hq
  exact back_bound hz.1 ht (cap_difference (range_U (beyond_good hp hp') hu hq) hh)
    (cap_difference (range_U (half_good hp') hu hq) hh)

variable {a : X → Vec r}

omit [Fintype X] [DecidableEq X] in
theorem col_lipschitz (hp : Good (polar a) p) (hq : q ∈ polar a) (hq' : q' ∈ polar a)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    U (polar a) p (bar z (half q) (half q')) -
      ((1-z)*U (polar a) p (half q)+z*U (polar a) p (half q')) ≤ 3*z*(16*scale r) := by
  have ht := col_concave hp (bar_polar (half_polar hq) (half_polar hq') hz)
    (beyond_polar hq hq') (back_range hz.1)
  rw [back_bar hz.1] at ht
  have hh := range_U hp (half_unit hq.1) (half_polar hq)
  have hu := cap_difference hh (range_U hp (beyond_unit hq.1 hq'.1) (beyond_polar hq hq'))
  have hv := cap_difference hh (range_U hp (half_unit hq'.1) (half_polar hq'))
  have h := back_bound (x := -U (polar a) p (half q))
    (y := -U (polar a) p (half q')) (u := -U (polar a) p (beyond q q'))
    (W := -U (polar a) p (bar z (half q) (half q'))) (B := 16*scale r) hz.1
    (by linarith only [ht]) (by linarith only [hu]) (by linarith only [hv])
  linarith only [h]

end LogRank.Corners
