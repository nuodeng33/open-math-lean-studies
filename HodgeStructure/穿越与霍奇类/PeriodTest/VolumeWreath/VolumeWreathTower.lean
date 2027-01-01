import VolumeWreathRead

/-! Aggregated test over all child words. Iteration followed by the one
final volume word leaves every initial coordinate at the target degree
with multiplicity one, and no coordinates strictly above it. -/
noncomputable section
namespace VolumeWreath.Palette
open scoped Classical

variable {p : Palette} {n : ℕ}

theorem transfer (f : p.A → ℕ) (hf : ∀ x, p.grade x < p.a + (n+1) → f x = 0) :
    p.step.atDegree (p.step.a + n) (p.expand f) = p.atDegree (p.a + (n+1)) f := by
  calc
    _ = ∑ w : p.Word (p.r+1), ∑ x,
        if weight w = p.step.a + n then count w x * f x else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      change (if weight w = p.step.a + n then (∑ x, count w x * f x) else 0) = _
      by_cases h : weight w = p.step.a + n <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => at_term f hf x

theorem on_floor (f : p.A → ℕ) : p.pay f p.volume = p.atDegree p.a f := by
  apply Finset.sum_congr rfl
  intro x _
  change p.low x * f x = _
  unfold low
  split <;> simp

def total : (n : ℕ) → (p : Palette) → (p.A → ℕ) → ℕ
  | 0, p, f => p.pay f p.volume
  | n+1, p, f => total n p.step (p.expand f)

theorem isolate (f : p.A → ℕ) (hf : ∀ x, p.grade x < p.a + n → f x = 0) :
    total n p f = p.atDegree (p.a+n) f := by
  induction n generalizing p with
  | zero => exact on_floor f
  | succ n ih =>
    exact (ih (p.expand f) (no_early f hf)).trans (transfer f hf)

theorem copies {x : p.A} (hx : p.a + n ≤ p.grade x) :
    total n p (atom x) = if p.grade x = p.a+n then 1 else 0 := by
  rw [isolate]
  · unfold atDegree
    rw [Finset.sum_eq_single x]
    · rw [self]
    · intro y _ h
      simp [other (p := p) h.symm]
    · simp
  intro y hy
  apply other
  rintro rfl
  omega

theorem strict (x : p.A) (hx : p.a + n < p.grade x) :
    total n p (atom x) = 0 := by rw [copies hx.le, ite_eq_right hx.ne']

theorem once (x : p.A) (hx : p.grade x = p.a + n) :
    total n p (atom x) = 1 := by rw [copies hx.ge, ite_eq_left hx]

end VolumeWreath.Palette
