module

public import LogRank.ChargeCriterion

/-! A sharp limiting quadratic bound on the sum of the two entropy
charges for opposite perturbations. The proof is finite. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

variable {a d z : ℝ}

theorem step_log (ha : 0 ≤ a) (hd : 0 ≤ d) (he : (2+d)*a ≤ d) :
    a * (Real.log (1+a) - Real.log (1-a)) ≤ (2+d)*a^2 := by
  have ht : 0 < 1-a := by nlinarith
  have hp : 0 < 1+a := by positivity
  rw [← Real.log_div hp.ne' ht.ne']
  have hs : (1+a)/(1-a)-1 ≤ (2+d)*a := by
    rw [sub_le_iff_le_add,div_le_iff₀ ht]
    nlinarith only [mul_le_mul_of_nonneg_right he ha]
  exact (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (div_pos hp ht)).trans hs) ha).trans_eq (by ring)

theorem opposite_entropy (hd : 0 ≤ d) (he : (2+d)*|a| ≤ d) :
    (1+a)*Real.log (1+a)+(1-a)*Real.log (1-a) ≤ (1+d)*a^2 := by
  have ht : |a| < 1 := by nlinarith [abs_nonneg a]
  have hp : 0 < 1+a := by linarith [(abs_lt.mp ht).1]
  have hm : 0 < 1-a := by linarith [(abs_lt.mp ht).2]
  have hh := Real.log_le_sub_one_of_pos (mul_pos hp hm)
  rw [Real.log_mul hp.ne' hm.ne'] at hh
  have hs := step_log (abs_nonneg a) hd he
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at hs
    linarith only [hh,hs]
  rw [abs_of_nonpos h,← sub_eq_add_neg,sub_neg_eq_add] at hs
  linarith only [hh,hs]

/-- Squared norm under the reference law. -/
def second (p u : X → ℝ) := avg (fun x => p x * u x^2)

def perturb (p u : X → ℝ) (t : ℝ) (x : X) := p x*(1+t*u x)

def Tiny (u : X → ℝ) (d t : ℝ) := ∀ x, (2+d)*|t*u x| ≤ d

omit [Fintype X] [Nonempty X] in
theorem Tiny.neg {t : ℝ} (e : Tiny u d t) : Tiny u d (-t) := by
  intro i
  rw [neg_mul,abs_neg]
  exact e i

omit [Fintype X] [Nonempty X] in
theorem Tiny.pos (h : ∀ i, 0 < p i) {t : ℝ} (hd : 0 ≤ d) (e : Tiny u d t) (i : X) :
    0 < perturb p u t i := by
  have ht : |t*u i| < 1 := by nlinarith [e i,abs_nonneg (t*u i)]
  exact mul_pos (h i) (by linarith only [(abs_lt.mp ht).1])

omit [Nonempty X] in
theorem Tiny.law (hp : Law p) (h : ∀ i, 0 < p i) {t : ℝ} (hd : 0 ≤ d) (e : Tiny u d t)
    (hu : ∑ x, p x * u x = 0) : Law (perturb p u t) := by
  refine ⟨fun i => (e.pos h hd i).le,?_⟩
  simp only [perturb,mul_add,mul_one,sum_add_distrib,hp.total]
  have h₁ : (∑ i, p i * (t*u i)) = 0 := by
    calc
      _ = t * ∑ i, p i * u i := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hu,mul_zero]
  rw [h₁,add_zero]

end LogRank.Signal
