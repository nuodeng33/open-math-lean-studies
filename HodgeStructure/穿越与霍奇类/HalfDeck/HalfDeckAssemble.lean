import HalfDeckRows
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace HalfDeck

variable {d m l : ℕ}

theorem compress (hm : 0<m) (u : Fin d → ℕ) (v : Fin d → ℕ → ℕ)
    (h : ∀ i, ∀ j < u i, 0 < v i j ∧ v i j < m) (z : Fin d → ℤ)
    (good : ∀ i, -(l:ℤ) ≤ z i ∧ z i + 2*u i ≤ l ∧ (z i-l)%2=0)
    (P : (Fin d → ℕ) → Prop)
    (low : ∀ x, (∀ i, x i ≤ m) → (∑ i, x i) ≤ target d m → P x)
    (duality : ∀ x, (∀ i, x i ≤ m) → P (flips m x) → P x) :
    ∃ f : Fin l → Fin d → ℕ, (∀ j, P (f j)) ∧
      (∀ i, ∀ j : Fin l, j.val < u i → f j i = v i j.val) ∧
      (∀ i, ∀ j : Fin l, u i ≤ j.val → f j i = 0 ∨ f j i = m) ∧
      (∀ i, ∃ t : ℕ, u i+t ≤ l ∧ 2*(t:ℤ)-l=z i ∧
        ∀ j : Fin l, f j i = m ↔ u i ≤ j.val ∧ j.val < u i+t) := by
  obtain ⟨f,hf,r⟩ := array hm u v h z good
  exact ⟨f,fun j => extend P low duality _ (hf j),r⟩

variable {G : Type*} [AddCommGroup G]

def word (q : G) (D : Fin d → G) (l : ℕ) (t : Fin d → ℤ) :=
  (l:ℤ) • q + ∑ i, t i • D i

theorem shift (q : G) (D : Fin d → G) (anchor : q+q+∑ i, D i=0)
    {a b : ℕ} (r : ℤ) (t u : Fin d → ℤ)
    (n : (a:ℤ) = b + (r+r)) (h : ∀ i, t i = u i + r) :
    word q D a t = word q D b u := by
  have z := congrArg (fun x : G => r • x) anchor
  simp only [smul_add,smul_zero] at z
  unfold word
  simp only [n,h,add_smul,Finset.sum_add_distrib,←Finset.smul_sum]
  calc
    _ = (b:ℤ) • q + (∑ i, u i • D i) + (r • q + r • q + r • ∑ i, D i) := by abel
    _ = _ := by rw [z,add_zero]

theorem matchWord (hd : 0<d) (q : G) (D : Fin d → G)
    (anchor : q+q+∑ i, D i=0) (a b : ℕ) (t u : Fin d → ℤ)
    (h : ∀ i, 2*t i-a = 2*u i-b) : word q D a t = word q D b u := by
  let i : Fin d := ⟨0,hd⟩
  have f := h i
  apply shift q D anchor (t i-u i)
  · omega
  · intro j
    have z := h j
    omega

end HalfDeck
