module

public import FrequencyPacking.Phase

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

abbrev Mesh := Fin 513 × Fin 513

def point (j : Fin 513) := ((j:ℕ):ℝ)/256 - (1:ℝ)

def center (i : Mesh) : ℂ := ⟨point i.1,point i.2⟩

lemma size : Fintype.card Mesh ≤ 2^20 := by
  rw [Fintype.card_prod,Fintype.card_fin]
  norm_num

lemma mesh_real (x : ℝ) (bound : |x| ≤ 1) :
    ∃ j, |x-point j| ≤ 1/256 := by
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have pos : 0 ≤ 256*(x+1) := by linarith
  have l := Nat.floor_le pos
  have h := Nat.lt_floor_add_one (256*(x+1))
  have upper : ⌊256*(x+1)⌋₊ < 513 := by
    exact_mod_cast (show ((⌊256*(x+1)⌋₊:ℕ):ℝ) < 513 by linarith only [l,hi])
  refine ⟨⟨_,upper⟩,?_⟩
  rw [point,abs_le]
  dsimp
  constructor <;>linarith only [l,h]

lemma mesh (z : ℂ) (bound : ‖z‖ ≤ 1) : ∃ i, ‖z-center i‖ ≤ 1/128 := by
  obtain ⟨i,hi⟩ := mesh_real z.re ((Complex.abs_re_le_norm z).trans bound)
  obtain ⟨j,hj⟩ := mesh_real z.im ((Complex.abs_im_le_norm z).trans bound)
  refine ⟨(i,j),(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |z.re - point i| + |z.im - point j| ≤ _
  linarith only [hi,hj]

open scoped ComplexConjugate

lemma cost (x y : ℂ) (unit : ‖x‖ = 1) (disk : ‖y‖ ≤ 1) :
    ‖x-y‖^2 ≤ 2*(1-(x*conj y).re) := by
  have ys := pow_le_pow_left₀ (norm_nonneg _) disk 2
  have xs := congrArg (fun t : ℝ => t^2) unit
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im] at ys xs ⊢
  linarith only [xs,ys]

lemma loss (x y q : ℂ) (unit : ‖x‖ = 1) (disk : ‖y‖ ≤ 1)
    (near : ‖y-q‖ ≤ 1/128) (bad : ¬‖x-q‖ ≤ 1/32) :
    1/8192 ≤ 1-(x*conj y).re := by
  have tri := norm_add_le (x-y) (y-q)
  rw [sub_add_sub_cancel] at tri
  have far : 1/64 ≤ ‖x-y‖ := by linarith only [tri,near,not_le.mp bad]
  linarith only [cost x y unit disk,pow_le_pow_left₀ (by norm_num) far 2]

end
end MultiplicationBudget.FrequencyPacking
