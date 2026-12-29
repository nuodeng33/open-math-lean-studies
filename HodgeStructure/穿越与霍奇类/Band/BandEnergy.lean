import BandBlocks

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def square (x : κ → ℝ) := dot x x

theorem square_nn (x : κ → ℝ) : 0 ≤ square x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem square_zero {x y : κ → ℝ} (h : square (x - y) = 0) : x = y := by
  funext i
  apply sub_eq_zero.mp
  exact mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg ((x-y) a))).mp h i (mem_univ i))

theorem diffSq (x y : κ → ℝ) :
    square (x-y) = square x - 2 * dot x y + square y := by
  unfold square dot
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem pairSum (p f : ι → ℝ) (i : ι) :
    ∑ j, mass p i j * f j = p i * (∑ j, p j * f j) - p i ^ 2 * f i := by
  classical
  have h (j : ι) : mass p i j * f j = p i * (p j * f j) -
      (if i = j then p i ^ 2 * f i else 0) := by
    by_cases e : i = j
    · subst j; simp [mass]; ring
    · simp [mass,e,mul_assoc]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum]
  simp

theorem partSum (p : ι → ℝ) (hp : ∑ i, p i = 1) (i : ι) :
    part p i = p i - p i ^ 2 := by
  simpa [part,hp] using pairSum p (fun _ => 1) i

theorem rowSum (p : ι → ℝ) (v : ι → κ → ℝ) :
    ∑ i, ∑ j, mass p i j * dot (v i) (v j) =
      square (avg p v) - ∑ i, p i ^ 2 * square (v i) := by
  simp_rw [fun i => pairSum p (fun j => dot (v i) (v j)) i]
  simp_rw [← right_distribute]
  rw [sum_sub_distrib, ← distribute]
  rfl

theorem dotBalance {p : ι → ℝ} (v : ι → κ → ℝ) (x : κ → ℝ) (hp : ∑ i, p i = 1)
    (hz : 0 < ∑ i, part p i) :
    (∑ i, part p i) * dot (avg (weights p) v) x =
      dot (avg p v) x - ∑ i, p i ^ 2 * dot (v i) x := by
  rw [distribute, distribute, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold weights
  rw [← mul_assoc, mul_div_cancel₀ _ hz.ne', partSum _ hp]
  ring

theorem totalBalance {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    ∑ i, part p i = 1 - ∑ i, p i^2 := by
  simp_rw [partSum p hp]
  rw [sum_sub_distrib, hp]

end Band
