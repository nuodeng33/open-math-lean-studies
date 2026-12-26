module

public import RankCompetition.NR01.TransferQuadratic

/-! Polarize the deficit on two vectors. The row equations
are only needed where the corresponding radial term is nonzero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
namespace Quadratic

variable {I : Type*}

def interaction (a b : I → ℝ) (c : I → I → ℝ) (i j : I) :=
  a i * c i j + a j * c j i - a i * a j - b i * b j

lemma interaction_symm (a b : I → ℝ) (c : I → I → ℝ) (i j : I) :
    interaction a b c i j = interaction a b c j i := by
  unfold interaction
  ring

variable [Fintype I]

def relates (a : I → ℝ) (c : I → I → ℝ) (u v : I → ℝ) :=
  ∀ i, u i ≠ 0 → a i ≠ 0 → ∑ j, c i j * v j = 1

lemma cross_row (a : I → ℝ) (c : I → I → ℝ) (u v : I → ℝ) (h : relates a c u v) :
    ∑ i, ∑ j, a i * c i j * u i * v j = ∑ i, a i * u i := by
  apply sum_congr rfl
  intro i _
  by_cases hu : u i = 0
  · simp [hu]
  by_cases ha : a i = 0
  · simp [ha]
  calc
    _ = ∑ j, (a i * u i) * (c i j * v j) := sum_congr rfl fun j _ => by ring
    _ = _ := by rw [← mul_sum,h i hu ha,mul_one]

lemma cross_square (a u v : I → ℝ) :
    ∑ i, ∑ j, a i * a j * u i * v j = (∑ i, a i * u i) * (∑ j, a j * v j) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma cross_sum (a b : I → ℝ) (c : I → I → ℝ) (u v : I → ℝ)
    (hu : relates a c u v) (hv : relates a c v u) :
    ∑ i, ∑ j, interaction a b c i j * u i * v j =
      (∑ i, a i * u i) + (∑ j, a j * v j) -
      (∑ i, a i * u i) * (∑ j, a j * v j) -
      (∑ i, b i * u i) * (∑ j, b j * v j) := by
  have he : ∑ i, ∑ j, a j * c j i * u i * v j = ∑ j, a j * v j := by
    rw [sum_comm,← cross_row a c v u hv]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [interaction,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [cross_row a c u v hu,he,cross_square,cross_square]

lemma interaction_eq {a b : I → ℝ} {c : I → I → ℝ} {u v : I → ℝ}
    (hu : relates a c u v) (hv : relates a c v u)
    (h : ∀ i j, u i ≠ 0 → v j ≠ 0 → interaction a b c i j = 0) :
    (∑ i, a i * u i) + (∑ j, a j * v j) -
      (∑ i, a i * u i) * (∑ j, a j * v j) -
      (∑ i, b i * u i) * (∑ j, b j * v j) = 0 := by
  rw [← cross_sum a b c u v hu hv]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : u i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  rw [h i j hi hj,zero_mul,zero_mul]

end Quadratic
end RankCompetition.NR01.Transfer
