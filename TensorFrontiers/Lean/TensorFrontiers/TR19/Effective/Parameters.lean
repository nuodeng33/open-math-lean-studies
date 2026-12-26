module

public import TensorFrontiers.TR19.Effective.Sources
public import TensorFrontiers.TR19.Effective.Isolate

/-! Bounds on individual axis equations, without computing a real root. -/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact TensorFrontiers.TR19.Isolation Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

def ValidBound (f : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} {b : ℕ} {S : Finset (ZPoly ι)[X]}, Rows b S → Family (f b) (projectOut S)

variable (f : ℕ → ℕ)

def after : ℕ → ℕ → ℕ
  | 0, b => b
  | r+1, b => f (splitBound (after r b))

theorem after_bound (hf : ValidBound f) {ι : Type} (L : List ι)
    {b : ℕ} {S : Finset (ZPoly ι)} (h : Family b S) :
    Family (after f L.length b) (eliminate L S) := by
  classical
  induction L with
  | nil => exact h
  | cons i L ih =>
    rw [List.length_cons, after]
    change Family _ (projectOut ((eliminate L S).image (isolate i)))
    refine hf ⟨Finset.card_image_le.trans (ih.1.trans (split_ge _)),?_⟩
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact lift_bound (ih.2 _ hp) i

def gapSize (b : ℕ) : ℕ := splitBound (after f 2 (4*b+11)) + 1

def gapStep (b : ℕ) : ℚ := 1 / (gapSize f b : ℚ)

theorem gapStep_pos (b : ℕ) : 0 < gapStep f b := by
  unfold gapStep gapSize
  positivity

private theorem gap_bound (hf : ValidBound f) {k : ℕ} {p q : ℤ[X]}
    (hp : Box k p) (hq : Box k q) :
    bound (Gap.family (p*q)) ≤ gapSize f k := by
  rw [← Gap.polynomials]
  unfold bound gapSize
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro P hP
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hP
  rw [Gap.test,some_guards] at hr
  have hh := after_bound f hf [some false,some true] (difference_input hp hq)
  have hu := axis_bound (hh.2 _ hr) none
  exact Finset.sup_le fun i _ => hu.2 i

theorem separated (hf : ValidBound f) {b : ℕ} {p q : ℤ[X]} {x y : ℝ}
    (hp : Box b p) (hp' : p ≠ 0) (hq : Box b q) (hq' : q ≠ 0)
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) (hy : q.eval₂ (Int.castRingHom ℝ) y = 0)
    (hne : x ≠ y) : (gapStep f b : ℝ) < |x-y| := by
  have hg := separation_lt (mul_ne_zero hp' hq')
    (x := x) (y := y) (by rw [eval₂_mul,hx,zero_mul]) (by rw [eval₂_mul,hy,mul_zero]) hne
  refine lt_of_le_of_lt ?_ hg
  apply (Rat.cast_le (K := ℝ)).mpr
  exact one_div_le_one_div_of_le
    (by exact_mod_cast bound_pos (Gap.family (p*q)))
    (by exact_mod_cast gap_bound f hf hp hq)

variable {d : ℕ} (n : Fin d → ℕ)

/-- The number of variables in the two elimination blocks and the
polynomial index are computed from the dimensions. -/
def rootSize : ℕ :=
  splitBound (after f (∏ i, n i)
    (startSize n + after f (∑ i, n i) (startSize n + startSize n))) + 1

theorem size_pos : 0 < rootSize f n := Nat.succ_pos _

private theorem len {α β : Type} [Fintype α] (g : α → β) :
    (labels g).length = Fintype.card α := by simp [labels]

theorem ratio_root (hf : ValidBound f) (hn : ∀ i, 0 < n i) :
    ∃ p : ℤ[X], Box (rootSize f n) p ∧ p ≠ 0 ∧
      p.eval₂ (Int.castRingHom ℝ) (tau n ^ 2) = 0 := by
  have h := after_bound f hf (labels (coord n)) (inputs n)
  have kin := join (sphere_input n) h
  have kt := after_bound f hf (labels (TR19.coeff n)) kin
  rw [len,index_count,len,entry_count] at kt
  obtain ⟨p,hp,hne,hroot⟩ := polynomial_certificate n hn
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
  rw [table,some_guards,inner,both_guards,every_guards] at hr
  exact ⟨_,(axis_bound (kt.2 _ hr) _).mono (Nat.le_succ _),hne,hroot⟩

end TensorFrontiers.TR19.Effective
