import VolumeWreathInsert

/-! The total coefficient contributed by one nonminimal source coordinate
at any specified weight, summed over all words of size r+1. -/
noncomputable section
namespace VolumeWreath.Palette
open scoped Classical

variable (p : Palette)

def atDegree (g : ℕ) (f : p.A → ℕ) : ℕ :=
  ∑ x, if p.grade x = g then f x else 0

def pay (f : p.A → ℕ) {k : ℕ} (w : p.Word k) : ℕ := ∑ x, count w x * f x

def expand (f : p.A → ℕ) : p.step.A → ℕ := p.pay f

variable {p} {n : ℕ}

theorem at_lift {x : p.A} (hx : p.grade x = p.a + (n+1)) :
    (∑ w : p.Word (p.r+1), if weight w = p.step.a + n then count w x else 0) = 1 := by
  have ha : p.a < p.grade x := by omega
  have hg : p.step.a + n = p.r * p.a + p.grade x := by
    change (p.r+1)*p.a+1+n = _
    rw [Nat.add_mul, one_mul]
    omega
  rw [Finset.sum_eq_single (lift x ha)]
  · rw [lift_weight, hg, ite_eq_left rfl, lift_self]
  · intro w _ hne
    split
    next h =>
      by_contra hpos
      exact hne (lift_only ha (Nat.pos_of_ne_zero hpos) (h.trans hg).le)
    next => rfl
  · simp

theorem above {x : p.A} (hx : p.a + (n+1) < p.grade x)
    (w : p.Word (p.r+1)) (hw : weight w ≤ p.step.a + n) :
    count w x = 0 := by
  by_contra h
  have h' := entry_cost (Nat.pos_of_ne_zero h)
  change weight w ≤ (p.r+1) * p.a + 1 + n at hw
  omega

theorem at_term (f : p.A → ℕ) (hf : ∀ x, p.grade x < p.a+(n+1) → f x = 0)
    (x : p.A) :
    (∑ w : p.Word (p.r+1),
      if weight w = p.step.a + n then count w x * f x else 0) =
      if p.grade x = p.a + (n+1) then f x else 0 := by
  rcases lt_trichotomy (p.grade x) (p.a + (n+1)) with h | h | h
  · simp [hf x h]
  · have he := congrArg (fun z => z * f x) (at_lift h)
    simpa [Finset.sum_mul, ite_mul, h] using he
  rw [ite_eq_right h.ne']
  apply Finset.sum_eq_zero
  intro w _
  split
  next hw => rw [above h w hw.le, zero_mul]
  next => rfl

theorem no_early (f : p.A → ℕ) (hf : ∀ x, p.grade x < p.a+(n+1) → f x = 0)
    (w : p.step.A) (he : p.step.grade w < p.step.a + n) :
    p.expand f w = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : count (p := p) (k := p.r+1) w x = 0
  · rw [h, zero_mul]
  have he' := entry_cost (Nat.pos_of_ne_zero h)
  change weight (p := p) (k := p.r+1) w < (p.r+1)*p.a+1+n at he
  rw [hf x (by omega), mul_zero]

end VolumeWreath.Palette
