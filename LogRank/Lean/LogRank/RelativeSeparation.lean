module

public import LogRank.PositiveSquare

/-! A relative potential at price n would force m to be at
most logarithmic in n, up to an additive logarithm of m. -/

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

theorem shift_constraint {T : Potential (Bits d) (Bits d)} (ht : Relative (Matrix.of (shifted (d := d) a b u)) n T) :
    2*b*u*d ≤ 2*priceAt n (a+b*(u^2+d)) := by
  have he (x y : Bits d) :
      pair (Matrix.of (shifted a b u)) (point x) (point y) = shifted a b u x y :=
    pair_point _ x y
  exact (shift_gap ht point_mass point_mass he).trans (shift_upper ht point_mass point_mass he)

def baseMass (m : ℕ) : ℝ := 3/(4*(1+(m:ℝ))^2)

theorem weight_pos (hm : 1 ≤ m) : 0 < weightOf m := by
  have : 0 < m := hm
  unfold weightOf
  positivity

theorem baseMass_eq (hm : 1 ≤ m) :
    (m:ℝ)^2*weightOf m + weightOf m*((m:ℝ)^2+(↑(m^2:ℕ):ℝ)) = baseMass m := by
  have : 0 < m := hm
  simp only [weightOf,baseMass,Nat.cast_pow]
  field_simp
  ring

theorem example_constraint {T : Potential (Bits (m^2)) (Bits (m^2))} (hm : 1 ≤ m) (ht : Relative (exampleTable m) n T) :
    (m:ℝ) ≤ 6*(log n-log (baseMass m)) := by
  have h := shift_constraint (d := m^2) (a := (m:ℝ)^2*weightOf m) (b := weightOf m)
    (u := m) ht
  rw [baseMass_eq hm,priceAt,Nat.cast_pow] at h
  have he : baseMass m = 3*weightOf m*m^2 := by
    rw [← baseMass_eq hm,Nat.cast_pow]
    ring
  nth_rw 1 [he] at h
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply le_of_mul_le_mul_left _ (show 0 < 2*weightOf m*m^2 from by
    have := weight_pos hm
    positivity)
  linarith only [h]

theorem example_width (hm : 1 ≤ m) (hw : Width (exampleTable m) n) :
    (m:ℝ) ≤ 6*(log n-log (baseMass m)) := by
  obtain ⟨T,ht⟩ := relative (fun x y => (example_range hm x y).2.trans (by norm_num)) hw
  exact example_constraint hm ht

end LogRank.Saddle
