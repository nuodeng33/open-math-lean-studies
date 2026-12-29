module

public import LogRank.MotionDictionary

/-! Only discarded frequencies contribute when the coset is enlarged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def error (H K : AddSubgroup G) (B : Finset G) (F : G → Matrix J J ℝ) (x : G) :=
  smooth (points H) (smooth B F) x - smooth (points K) (smooth B F) x

omit [Fintype J] in
theorem mode (hG : Spread.Binary G) (hχ : Signs χ) (F : G → Matrix J J ℝ)
    (H : AddSubgroup G) (B : Finset G) (i : I) (a b : J) :
    coef χ i (fun x => smooth (points H) (smooth B F) x a b) =
      if trivialOn χ H i then avg B (χ i) * coef χ i (fun x => F x a b) else 0 := by
  simp only [smooth_entry]
  rw [coef_smooth hG hχ i (points H) (fun y => avg B (fun z => F (y+z) a b)),
    coef_smooth hG hχ i B (fun y => F y a b)]
  split
  next ht =>
    have hh : avg (points H) (χ i) = 1 :=
      (avg_congr (fun x hx => ht x (mem_points.mp hx))).trans (avg_const (has_zero H) 1)
    rw [hh,one_mul]
  next hn => rw [freq_avg hG hχ hn,zero_mul]

theorem discard (hG : Spread.Binary G) (hχ : Signs χ) (F : G → Matrix J J ℝ)
    (B : Finset G) (hh : H ≤ K) (i : I) :
    weight (error H K B F) (χ i) =
      if trivialOn χ H i ∧ ¬trivialOn χ K i then
        (avg B (χ i))^2 * weight F (χ i) else 0 := by
  have he (a b) : coef χ i (fun x => error H K B F x a b) =
      (if trivialOn χ H i ∧ ¬trivialOn χ K i then avg B (χ i) else 0) *
        coef χ i (fun x => F x a b) := by
    simp only [error,Matrix.sub_apply]
    rw [coef_sub χ i (fun x => smooth (points H) (smooth B F) x a b),mode hG hχ,
      mode hG hχ]
    by_cases h : trivialOn χ K i
    · have h' : trivialOn χ H i := fun x hx => h x (hh hx)
      simp [h,h']
    by_cases h' : trivialOn χ H i <;> simp [h,h']
  unfold coef at he
  simp only [weight,he,mul_pow,← Finset.mul_sum]
  split <;> simp

theorem cut_price (hG : Spread.Binary G) (hχ : Signs χ) (hr : Retains χ F p H K)
    (B : Finset G) (i : I) :
    2^(2*p)*weight (error H K B F) (χ i) ≤
    (Fintype.card G:ℝ)^2 * (avg B (χ i))^2 := by
  rw [discard hG hχ _ _ hr.1]
  split
  next hh =>
    have he : 2^(2*p) * weight F (χ i) < (Fintype.card G:ℝ)^2 := by
      apply lt_of_not_ge
      intro h
      exact hh.2 (hr.2 _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h⟩) hh.1)
    rw [mul_left_comm,mul_comm ((Fintype.card G:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left he.le (sq_nonneg _)
  rw [mul_zero]
  positivity

end LogRank.Motion
