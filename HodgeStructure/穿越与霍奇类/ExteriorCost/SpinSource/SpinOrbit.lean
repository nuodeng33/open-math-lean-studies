import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SpinSource

def signed (v : Fin n → ℤ) (a : Fin n → Bool) (i : Fin n) : ℤ :=
  if a i then -v i else v i

structure Table (n d : ℕ) where
  wt : Fin d → Fin n → ℤ
  root : ∀ e i j, ∃ k : ℤ, wt e i - wt e j = 2*k
  signs : ∀ e a, ∃ f, wt f = signed (wt e) a
  reads : ∀ e i, ∃ p q : ℤ,
    (p=1 ∨ p= -1) ∧ (q=1 ∨ q= -1) ∧ p-q = 2*wt e i

variable {n d : ℕ}

theorem width (T : Table n d) (e : Fin d) (i : Fin n) :
    -1 ≤ T.wt e i ∧ T.wt e i ≤ 1 := by
  obtain ⟨p,q,hp,hq,hpq⟩ := T.reads e i
  omega

theorem occupied (T : Table n d) {e : Fin d} {i : Fin n}
    (h : T.wt e i ≠ 0) (j : Fin n) : T.wt e j ≠ 0 := by
  obtain ⟨k,hk⟩ := T.root e i j
  have hi := width T e i
  omega

theorem distinct {v : Fin n → ℤ} (h : ∀ i, v i ≠ 0) :
    Function.Injective (signed v) := by
  intro a b hab
  funext i
  have hh := congrFun hab i
  have hn := h i
  unfold signed at hh
  cases h₁ : a i <;> cases h₂ : b i <;> simp [h₁,h₂] at hh ⊢ <;> omega

theorem orbit (T : Table n d) {e : Fin d} {i : Fin n}
    (h : T.wt e i ≠ 0) : 2^n ≤ d := by
  choose pick hp using T.signs e
  have hi : Function.Injective pick := by
    intro a b hab
    apply distinct (occupied T h)
    exact (hp a).symm.trans ((congrArg T.wt hab).trans (hp b))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective pick hi

end SpinSource
