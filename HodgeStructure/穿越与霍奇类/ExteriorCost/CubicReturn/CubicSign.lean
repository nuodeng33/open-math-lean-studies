import CubicSample

namespace CubicReturn
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def col (t : I → J → ℝ) (x : I → ℝ) (j : J) := ∑ i, t i j * x i

def signedOp (t : I → J → ℝ) (s : I → ℝ) (x : I → ℝ) (k : I) :=
  ∑ j, t k j * ∑ i, (s i * t i j) * x i

theorem signedValue (t : I → J → ℝ) (s : I → ℝ) {x : I → ℝ}
    {a : ℝ} (h : ∀ i, s i * x i = a * x i) (k : I) :
    signedOp t s x k = a * ∑ j, t k j * col t x j := by
  unfold signedOp col
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  calc
    _ = (t k j * t i j) * (s i * x i) := by ring
    _ = _ := by rw [h];ring

theorem signedForm (t : I → J → ℝ) (s : I → ℝ) {x : I → ℝ}
    {a : ℝ} (h : ∀ i, s i * x i = a * x i) :
    ∑ i, x i * signedOp t s x i = a * ∑ j, col t x j ^ 2 := by
  simp only [signedValue t s h, ← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [pow_two]
  nth_rw 2 [col]
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem null_slices (t : I → J → ℝ) (s : I → ℝ) {x : I → ℝ}
    {a : ℝ} (h : ∀ i, s i * x i = a * x i) (ha : a ≠ 0) :
    (∀ i, signedOp t s x i = 0) ↔ (∀ j, col t x j = 0) := by
  constructor
  · intro hx
    have he := signedForm t s h
    simp only [hx,mul_zero,sum_const_zero] at he
    have hh := (mul_eq_zero.mp he.symm).resolve_left ha
    have hh₁ := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (col t x j))).mp hh
    exact fun j => sq_eq_zero_iff.mp (hh₁ j (mem_univ _))
  · intro hz i
    rw [signedValue t s h]
    simp [hz]

theorem signed_isolation (t : I → J → ℝ) (s : I → ℝ) {x : I → ℝ}
    {a u : ℝ} (h : ∀ i, s i * x i = a * x i) (ha : a ≠ 0)
    (hx : ∃ i, x i ≠ 0) (hu : u ≠ 0)
    (hm : ∀ i, signedOp t s x i = u*x i) : 0 < a*u := by
  have he := signedForm t s h
  simp_rw [hm,← mul_assoc,mul_comm _ u,mul_assoc,← pow_two] at he
  rw [← mul_sum] at he
  have hp : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i,hi⟩ := hx
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have ht := sum_nonneg (s:=univ) fun j _ => sq_nonneg (col t x j)
  have hh : 0 ≤ (a*u)*(∑ i, x i^2) := by
    rw [mul_assoc,he,←mul_assoc,←pow_two]
    exact mul_nonneg (sq_nonneg _) ht
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh hp) (mul_ne_zero ha hu).symm

end CubicReturn
