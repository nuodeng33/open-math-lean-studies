import VerticalNull
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace VerticalSpin

open Module

variable {K E Y U : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] {A D : ℕ → Endo K E}

theorem measure {n j g : ℕ} (h : DualFlag A D n)
    (hE : finrank K E = 512) (hU : finrank K U = g)
    (lift : common A n →ₗ[K] (Fin n → Fin j → U))
    (zero : ∀ x, lift x=0 → x=0) :
    512 ≤ 2^n * (n*j*g) := by
  have hj : Function.Injective lift :=
    (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => zero x hx))
  have hr := LinearMap.finrank_le_finrank_of_injective hj
  rw [finrank_pi_fintype,finrank_pi_fintype,hU] at hr
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hr
  rw [← hE,← dyadic h n (le_refl _)]
  exact Nat.mul_le_mul_left _ (by rw [Nat.mul_assoc]; exact hr)

theorem bound {d e m r n g : ℕ}
    (hm : m ≤ d) (he : e ≤ d) (hr : 1 ≤ r) (hn : n+r=m+1)
    (h : 512 ≤ 2^n * (n*(e+r)*g)) :
    512 ≤ 2^d * (d*(d+1)*g) := by
  have h₁ : n ≤ d := by omega
  have h₂ : n*(e+r) ≤ d*(d+1) := by
    have ht : n + r ≤ d + 1 := by omega
    have hs := Nat.mul_le_mul_left n he
    have hu := Nat.mul_le_mul_left d ht
    have hv := Nat.mul_le_mul_right r h₁
    nlinarith
  exact le_trans h (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h₁)
    (Nat.mul_le_mul_right g h₂))

theorem series {d e m r n g : ℕ} (h : DualFlag A D n)
    (hE : finrank K E = 512) (hU : finrank K U = g)
    (hm : m ≤ d) (he : e ≤ d) (hr : 1 ≤ r) (hn : n+r=m+1)
    (lift : common A n →ₗ[K] (Fin n → Fin (e+r) → U))
    (zero : ∀ x, lift x=0 → x=0) :
    512 ≤ 2^d * (d*(d+1)*g) :=
  bound hm he hr hn (measure h hE hU lift zero)

theorem small {d g : ℕ} (h : 512 ≤ 2^d * (d*(d+1)*g)) :
    (d=2 → 22 ≤ g) ∧ (d=3 → 6 ≤ g) ∧ (d=4 → 2 ≤ g) ∧ 1 ≤ g := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl; norm_num at h; omega
  · rintro rfl; norm_num at h; omega
  · rintro rfl; norm_num at h; omega
  · by_contra! h₁
    have hz : g=0 := by omega
    simp [hz] at h

end VerticalSpin
