module

public import LogRank.SamplerBarrier

/-! A portion of a nonnegative approximation with small total
mass has small score. The bound only uses a second moment
under the weighted law. -/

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

variable {L V : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

def quadratic (L : Matrix (Bits d) (Bits d) ℝ) :=
  avg (fair _) (fun x => avg (fair _) (fun y => hits x y^2*L x y))

theorem quad_reflect (m : ℕ) (x y : Bits (m^2)) :
    hits x y^2*exampleTable m x y +
    hits x (reverseSigns y)^2*exampleTable m x (reverseSigns y) =
    2*weightOf m*(2*(m:ℝ)^2*hits x y^2+hits x y^4) := by
  simp only [exampleTable,Matrix.of_apply,shifted,reflect]
  ring

theorem quad_row (hm : 1 ≤ m) (x : Bits (m^2)) :
    avg (fair _) (fun y => hits x y^2*exampleTable m x y) ≤ 5*weightOf m*(m:ℝ)^4 := by
  have h := mirror fun y => hits x y^2*exampleTable m x y
  simp only [quad_reflect,avg_scale,avg_plus,hits_second,Nat.cast_pow] at h
  have hu := mul_le_mul_of_nonneg_left (hits_fourth x) (weight_pos hm).le
  rw [Nat.cast_pow] at hu
  linarith

theorem quad_bound (hm : 1 ≤ m) (hf : ∀ x y, V x y ≤ 2*exampleTable m x y) :
    quadratic V ≤ 10*weightOf m*(m:ℝ)^4 := by
  have hv (x) : avg (fair _) (fun y => hits x y^2*V x y) ≤ 10*weightOf m*(m:ℝ)^4 := by
    have hi (y) : hits x y^2*V x y ≤ 2*(hits x y^2*exampleTable m x y) := by
      linarith only [mul_le_mul_of_nonneg_left (hf x y) (sq_nonneg (hits x y))]
    have hh := avg_mono (fair_mass _) hi
    rw [avg_scale] at hh
    linarith only [hh,quad_row hm x]
  exact (avg_mono (fair_mass _) hv).trans_eq (avg_const (fair_mass _) _)

theorem score_trade {L : Matrix (Bits d) (Bits d) ℝ} (hl : ∀ x y, 0 ≤ L x y)
    (c : ℝ) : (2*c)*test L ≤ c^2*densityOf L + quadratic L := by
  have hv (x y) : 2*c*((-hits x y)*L x y) ≤ c^2*L x y + hits x y^2*L x y := by
    linarith only [mul_nonneg (sq_nonneg (hits x y+c)) (hl x y)]
  have hh := avg_mono (fair_mass _) fun x => avg_mono (fair_mass _) (hv x)
  simp only [avg_plus,avg_scale] at hh
  exact hh

theorem mass_bound (hm : 1 ≤ m) (hf : ∀ x y, L x y ≤ 2*exampleTable m x y) :
    densityOf L ≤ 2*baseMass m := by
  have hh := avg_mono (fair_mass _) fun x => avg_mono (fair_mass _) (hf x)
  simp only [avg_scale,exampleTable,Matrix.of_apply,shift_fair,baseMass_eq hm,
    avg_const (fair_mass _)] at hh
  exact hh

end LogRank.Saddle
