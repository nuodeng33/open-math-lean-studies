import PeriodExact
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas

namespace Period

structure Form (V : Type*) where
  norm : V → ℤ
  pair : V → V → ℤ
  move : V → V → ℤ → V
  step : ∀ u v a, norm (move u v a)=norm u+a*pair u v+a^2*norm v
  spur : ∀ u v a, pair (move u v a) v=pair u v+2*a*norm v

variable {V : Type*} {Q : Form V} {u v : V}
variable {m t : ℤ}

def basis (Q : Form V) (p : ℕ) : Prop :=
    ∃ u v, (p:ℤ) ∣ Q.norm u ∧ (p:ℤ) ∣ Q.norm v ∧ (p:ℤ) ∣ Q.pair u v-1

def solves (Q : Form V) (p : ℕ) (t : ℤ) (r : ℕ) : Prop :=
    ∃ u v, (p:ℤ)^r ∣ Q.norm u-t ∧ (p:ℤ) ∣ Q.pair u v-1

theorem linear {p : ℕ} (h : basis Q p) (t : ℤ) : solves Q p t 1 := by
  obtain ⟨a,b,⟨i,hi⟩,⟨j,hj⟩,k,hk⟩ := h
  refine ⟨Q.move a b t,b,⟨i+t*k+t^2*j,?_⟩,⟨k+2*t*j,?_⟩⟩
  · rw [Q.step,pow_one]
    linear_combination hi+t*hk+t^2*hj
  · rw [Q.spur]
    linear_combination hk+2*t*hj

end Period
