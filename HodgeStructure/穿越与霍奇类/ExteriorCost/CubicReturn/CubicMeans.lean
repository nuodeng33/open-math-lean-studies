import CubicOdd

namespace CubicReturn
open Finset

variable {I : Type*} [Fintype I]

def avg (p x : I → ℝ) := ∑ i, p i * x i

def Law (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

theorem affineAvg {p : I → ℝ} (hp : Law p) (x y : I → ℝ) (a b c : ℝ) :
    avg p (fun i => a+b*x i+c*y i) = a+b*avg p x+c*avg p y := by
  unfold avg
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul, hp.2,one_mul]
  simp only [mul_sum]
  congr 1
  · congr 1
    exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

theorem avgLe {p : I → ℝ} (hp : Law p) {x y : I → ℝ}
    (h : ∀ i, x i ≤ y i) : avg p x ≤ avg p y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

theorem smallCov (n : ℕ) {p x : I → ℝ} (hp : Law p) (hl : ∀ i, -1 ≤ x i)
    (hu : ∀ i, x i ≤ 1) (hm : avg p x = 0) (hc : avg p (fun i => (x i)^2) ≤ 1/2) :
    avg p (fun i => (x i)^(2*n+1)) ≤ (1-(1/4:ℝ)^n)/3 := by
  apply (avgLe hp (fun i => Major.hermite n (hl i) (hu i))).trans
  unfold Major.val
  rw [affineAvg hp x (fun i => x i^2),hm,← Major.formula]
  linarith [mul_le_mul_of_nonneg_left hc (Major.valid n).2.1]

theorem chord (r : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ 1) :
    (1-a)*x^r ≤ (1-x)*a^r + (x-a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (ha.trans hl)
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr (pow_le_one₀ ha (hl.trans hu) (n:=r)))
    rw [pow_succ,pow_succ]
    linarith

theorem tangent (r : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a^r+(r:ℝ)*a^(r-1)*(x-a) ≤ x^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel] at ih
      rw [Nat.add_sub_cancel,pow_succ _ (r+1),pow_succ _ (r+1),Nat.cast_succ]
      have h1 := mul_le_mul_of_nonneg_left ih hx
      have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (r+1))
        (pow_nonneg ha r)) (sq_nonneg (x-a))
      rw [pow_succ a r] at h1 ⊢
      linarith

end CubicReturn
