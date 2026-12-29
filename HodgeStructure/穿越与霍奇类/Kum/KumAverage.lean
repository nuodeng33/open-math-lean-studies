import KumSharp

namespace KumData.Orbit
open Finset
noncomputable section

theorem contracted (x : ℝ) (p : Pt → ℝ)
    (h : ∀ (y : ℝ) (r : Pt → ℝ),
      (x*y + ∑ i, p i * r i)^2 ≤ y^2 + ∑ i, (r i)^2) :
    x^2 + (∑ i, p i ^ 2) ≤ 1 := by
  have hc := h x p
  simp only [← sq] at hc
  by_contra! h'
  nlinarith [sq_nonneg (x^2 + (∑ i, p i ^ 2) - 1)]

variable {κ : Type*} [Fintype κ]

theorem averaged (v : κ → ℝ) (p : κ → Pt → ℝ) (w : κ → ℝ)
    (ht : (∑ k, w k) = 1) (hn : ∀ k, 0 ≤ w k)
    (hb : ∀ k, v k ^ 2 + (∑ i, p k i ^ 2) ≤ 1) :
    (∑ k, w k * v k)^2 + ∑ i, (∑ k, w k * p k i)^2 ≤ 1 := by
  have step (t : κ → ℝ) : (∑ k, w k * t k)^2 ≤ ∑ k, w k * t k ^ 2 := by
    let r := ∑ k, w k * t k
    have g : ∑ k, w k * t k * (2*r) ≤ ∑ k, (w k * t k ^ 2 + w k * r^2) :=
      sum_le_sum fun k _ => by nlinarith [mul_nonneg (hn k) (sq_nonneg (t k - r))]
    rw [← sum_mul,sum_add_distrib,← sum_mul,ht] at g
    unfold r at g
    linarith
  have q := sum_le_sum (s := univ) fun i _ => step (fun k => p k i)
  rw [sum_comm (f := fun i k => w k * p k i ^ 2)] at q
  refine (add_le_add (step v) q).trans ?_
  rw [← sum_add_distrib]
  conv_rhs => rw [← ht]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum, ← mul_add]
  exact mul_le_of_le_one_right (hn k) (hb k)

theorem many (a b c d : ℝ) (μ : Lab → ℝ)
    (v : Lab → κ → ℝ) (p : Lab → κ → Pt → ℝ) (w : Lab → κ → ℝ)
    (hu : UnitSpin a b c d μ (fun l => ∑ k, w l k * v l k)
      (fun l i => ∑ k, w l k * p l k i))
    (hm : ∀ l, 0 ≤ μ l) (ht : ∀ l, ∑ k, w l k = 1)
    (hn : ∀ l k, 0 ≤ w l k)
    (hb : ∀ l k (y : ℝ) (r : Pt → ℝ),
      (v l k*y + ∑ i, p l k i * r i)^2 ≤ y^2 + ∑ i, (r i)^2) :
    radius a b c d ≤ 1 := by
  apply sharp.mp
  exact ⟨_,_,_,hu,hm,fun l => averaged (v l) (p l) (w l) (ht l) (hn l)
    (fun k => contracted _ _ (hb l k))⟩

end
end KumData.Orbit
