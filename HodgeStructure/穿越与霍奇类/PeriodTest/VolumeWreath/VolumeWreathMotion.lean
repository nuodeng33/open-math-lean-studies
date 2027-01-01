import VolumeWreathMain

/-! Permuting the original homogeneous basis within each degree does
not change any final count. -/
noncomputable section
namespace VolumeWreath.Palette

structure Motion (p : Palette) where
  e : p.A ≃ p.A
  grade : ∀ x, p.grade (e x) = p.grade x

namespace Motion

variable {p : Palette} (u : p.Motion) {k : ℕ}

def inv : p.Motion where
  e := u.e.symm
  grade := fun x => by simpa using (u.grade (u.e.symm x)).symm

def move (w : p.Word k) : p.Word k := by
  refine ⟨fun x => count w (u.e x), ?_, ?_⟩
  · exact (Equiv.sum_comp u.e (count w)).trans (size w)
  intro x h
  exact simple w (u.e x) (by rw [u.grade, h])

theorem moved (w : p.Word k) (x : p.A) :
    count (u.move w) x = count w (u.e x) := rfl

theorem reverse (w : p.Word k) : u.inv.move (u.move w) = w := by
  apply ext_count
  intro x
  rw [moved, moved]
  change count w (u.e (u.e.symm x)) = count w x
  rw [Equiv.apply_symm_apply]

theorem reverseInv (w : p.Word k) : u.move (u.inv.move w) = w := by
  apply ext_count
  intro x
  rw [moved, moved]
  change count w (u.e.symm (u.e x)) = count w x
  rw [Equiv.symm_apply_apply]

theorem pay_move (f : p.A → ℕ) (w : p.Word k) :
    p.pay (f ∘ u.e) (u.move w) = p.pay f w := by
  exact Equiv.sum_comp u.e (fun x => count w x * f x)

theorem move_weight (w : p.Word k) : weight (u.move w) = weight w := by
  have he : p.grade ∘ u.e = p.grade := funext u.grade
  have h := u.pay_move p.grade w
  rw [he] at h
  exact h

def step : p.step.Motion where
  e := ⟨u.inv.move, u.move, u.reverseInv, u.reverse⟩
  grade := u.inv.move_weight

theorem equivariant (f : p.A → ℕ) : p.expand (f ∘ u.e) = p.expand f ∘ u.step.e := by
  funext w
  have h := u.pay_move f (u.inv.move (k := p.r+1) w)
  rw [u.reverseInv (k := p.r+1) w] at h
  exact h

theorem stable (n : ℕ) (f : p.A → ℕ) : total n p (f ∘ u.e) = total n p f := by
  induction n generalizing p with
  | zero =>
    have h := u.pay_move f p.volume
    rw [volume_only (u.move p.volume) (by rw [u.move_weight, volume_weight])]  at h
    exact h
  | succ n ih =>
    rw [total, total, u.equivariant]
    exact ih u.step (p.expand f)

end Motion

open scoped Classical

theorem constant_on_grade (n : ℕ) {p : Palette} {x y : p.A}
    (h : p.grade x = p.grade y) : total n p (atom x) = total n p (atom y) := by
  let u : p.Motion := {
    e := Equiv.swap x y
    grade := by
      intro z
      by_cases h₁ : z = x
      · subst z; simpa using h.symm
      by_cases h₂ : z = y
      · subst z; simpa using h
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  }
  have hcomp : atom y = atom x ∘ u.e := by
    funext z
    have hiff : x = u.e z ↔ y = z := by
      have hx : u.e.symm x = y := Equiv.swap_apply_left x y
      rw [← Equiv.symm_apply_eq, hx]
    simp [atom, hiff]
  rw [hcomp, u.stable]

end VolumeWreath.Palette
