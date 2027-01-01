module

public import LogRank.GroveGram

/-! An energy estimate for arbitrary real matrices on a separated family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


theorem row_energy (h : ∀ i ∈ s, en (v i) ≤ 1) (ha : 0 ≤ η)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |v i ⬝ᵥ v j| ≤ η) (u : H → ℝ) :
    ∑ i ∈ s, (u ⬝ᵥ v i)^2 ≤ (1 + (s.card:ℝ)*η) * en u := by
  let d (i : I) := u ⬝ᵥ v i
  let z := ∑ i ∈ s, d i • v i
  have hz : u ⬝ᵥ z = ∑ i ∈ s, (d i)^2 := by
    simp only [z,d, dotProduct_sum, dotProduct_smul, smul_eq_mul,sq]
  have hs := Angle.cs u z
  rw [hz] at hs
  have hh : (∑ i ∈ s, (d i)^2)^2 ≤ en u * ((1 + (s.card:ℝ)*η) * ∑ i ∈ s, (d i)^2) :=
    hs.trans (mul_le_mul_of_nonneg_left (gram h ha hp d) (Angle.nn _))
  rw [sq,← mul_assoc, mul_comm (en u)] at hh
  rcases (show 0 ≤ ∑ i ∈ s, (d i)^2 by positivity).eq_or_lt with he|he
  · change (∑ i ∈ s, (d i)^2) ≤ _
    rw [← he]
    exact mul_nonneg (by positivity) (Angle.nn _)
  exact le_of_mul_le_mul_right hh he

theorem energy (h : ∀ i ∈ s, en (v i) ≤ 1) (ha : 0 ≤ η)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |v i ⬝ᵥ v j| ≤ η) (Q : Matrix Z H ℝ) :
    ∑ i ∈ s, test Q (v i) ≤ (1 + (s.card:ℝ)*η) * Angle.mass Q := by
  have eq (i : I) : test Q (v i) = ∑ z, ((Q z) ⬝ᵥ v i)^2 := en_sum (Q *ᵥ v i)
  simp_rw [eq]
  rw [sum_comm,mass_rows,Finset.mul_sum]
  exact sum_le_sum fun z _ => row_energy h ha hp (Q z)

end LogRank.Grove
