import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Function.Iterate

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

/-- An additive Lefschetz action. The degree is centered at the middle. -/
structure Frame (A : Type*) [AddCommGroup A] where
  wt : ℤ → AddSubgroup A
  L : A →+ A
  bound : ℕ
  low : ∀ {i : ℤ} {x : A}, i < -(bound : ℤ) → x ∈ wt i → x = 0
  shift : ∀ {i : ℤ} {x : A}, x ∈ wt i → L x ∈ wt (i+2)
  detect : ∀ (n : ℕ) {x : A}, x ∈ wt (-(n : ℤ)) → L^[n] x = 0 → x = 0
  cover : ∀ (n : ℕ) {x : A}, x ∈ wt n → ∃ y ∈ wt (-(n : ℤ)), L^[n] y = x

theorem step {i : ℤ} {x : A} (P : Frame A) (h : x ∈ P.wt i) (m : ℕ) :
    P.L^[m] x ∈ P.wt (i + 2*m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [show i + 2 * (↑(m + 1) : ℤ) = i + 2 * m + 2 by omega]
    exact P.shift ih

theorem commute (f : A →+ B) (P : Frame A) (Q : Frame B)
    (hf : ∀ x, f (P.L x) = Q.L (f x)) (m : ℕ) (x : A) :
    f (P.L^[m] x) = Q.L^[m] (f x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hf, ih, Function.iterate_succ_apply']

end HodgeWindow
