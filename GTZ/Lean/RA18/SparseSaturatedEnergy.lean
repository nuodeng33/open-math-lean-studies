module

public import RA18.SparseSaturatedInside
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A directional loss forces a positive credit, contradicting the cost gap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {K L : Finset ι}
def tail (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) (x : Fin r → ℝ) :=
  ∑ i ∈ Iᶜ, w i * ((A *ᵥ x) i)^2

theorem diff (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) (x : Fin r → ℝ) :
    gap A w I x = head A w I x - tail A w I x := by
  unfold gap cost head tail
  simp only [sub_mul,one_mul,sum_sub_distrib,sub_sub,sum_add_sum_compl]

omit [Fintype ι] [DecidableEq ι] in
theorem credit_pos (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1) {x : Fin r → ℝ}
    (hp : 0 < ∑ i ∈ L, ((A *ᵥ x) i)^2) : 0 < credit A w L x := by
  have hh (i) : 0 < w i / (1 - w i) := div_pos (hw i) (sub_pos.mpr (ht i))
  have he : ∃ i ∈ L, (A *ᵥ x) i ≠ 0 := by
    by_contra! hn
    exact hp.ne' (sum_eq_zero (fun i hi => sq_eq_zero_iff.mpr (hn i hi)))
  obtain ⟨i,hi,h⟩ := he
  exact (mul_pos (hh i) (sq_pos_of_ne_zero h)).trans_le (single_le_sum
    (f := fun i => w i / (1 - w i) * ((A *ᵥ x) i)^2)
    (fun j _ => mul_nonneg (hh j).le (sq_nonneg _)) hi)

omit [DecidableEq ι] in
theorem head_pos (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∀ i, w i < 1) (hi : Wins A w I) {x : Fin r → ℝ}
    (hx : x ≠ 0) : 0 < head A w I x := by
  have hp := (cost_pos ha hw hx).trans_le (hi x)
  have he : ∃ i ∈ I, (A *ᵥ x) i ≠ 0 := by
    by_contra! hn
    exact hp.ne' (sum_eq_zero (fun i hi => sq_eq_zero_iff.mpr (hn i hi)))
  obtain ⟨i,hi,h⟩ := he
  exact (mul_pos (sub_pos.mpr (ht i)) (sq_pos_of_ne_zero h)).trans_le (single_le_sum
    (f := fun i => (1 - w i) * ((A *ᵥ x) i)^2)
    (fun j _ => mul_nonneg (sub_nonneg.mpr (ht j).le) (sq_nonneg _)) hi)

theorem young {D b : ℝ} (hd : 0 < D) (hd' : D < 1) (hw : ∀ i, 0 < w i)
    {x : Fin r → ℝ} (h : tail A w I x ≤ D*b) (y : Fin r → ℝ) :
    (1-D)*tail A w I (x+y) ≤ (1-D)*b + tail A w I y := by
  apply le_of_mul_le_mul_left _ hd
  have hu : D*((1-D)*tail A w I (x+y)) ≤
      (1-D)*tail A w I x + D*tail A w I y := by
    unfold tail
    rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_add,Pi.add_apply]
    nlinarith only [mul_nonneg (hw i).le (sq_nonneg
      ((1-D)*(A *ᵥ x) i - D*(A *ᵥ y) i))]
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hd'.le)])

theorem impossible (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∀ i, w i < 1) (hi : Wins A w I) {D E b : ℝ} (hd : 0 < D) (hd' : D < 1)
    (hc : D+E < 1) (hb : 0 ≤ b) {x y : Fin r → ℝ} (hx : x ≠ 0)
    (h : tail A w I x ≤ D*b)
    (hy : gap A w I y = 0) (hc' : head A w I y ≤ E * credit A w L x)
    (hg : (∑ i ∈ L, ((A *ᵥ x) i)^2) + credit A w L x ≤ head A w I (x+y))
    (hl : gap A w I x + b ≤ ∑ i ∈ L, ((A *ᵥ x) i)^2) : False := by
  have hz : gap A w I (x+y) = gap A w I x := by
    simpa using gap_translate (fun z => sub_nonneg.mpr (hi z)) hy x 1
  rw [diff] at hy hl
  rw [diff,diff] at hz
  have hp := credit_pos hw ht (L := L) (x := x) (A := A) (by
    linarith only [head_pos ha hw ht hi hx,h,hl,mul_le_of_le_one_left hb hd'.le])
  have he : b + credit A w L x ≤ tail A w I (x+y) := by linarith only [hl,hg,hz]
  have hu := mul_lt_mul_of_pos_right (show E < 1-D by linarith only [hc]) hp
  linarith only [hy,hc',hu,young hd hd' hw h y,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd'.le)]

end RA18.Weight.Saturated
