module

public import LogRank.CanopyFreeProducts

/-! Reserve one inverse power from the first step to retain the existing dense bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H J Z X : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {x : X → H → ℝ}

def reserve (K m : ℕ) : ℝ := if m = 0 then 0 else 1/(K:ℝ)^2400

def Guard (K : ℕ) (R : ℝ) (x : X → H → ℝ) (V : Finset X)
    (Q : Matrix Z (Deck H J m) ℝ) : Prop :=
  ∀ i : ℕ → X, Uses V m i → ∀ v : J → ℝ, en v ≤ 1 →
    test Q (branch x i v m) + reserve K m ≤ high K R m (Angle.mass Q)

theorem reserved_step {A : Matrix J J ℝ} {u : J → ℝ} {t v : ℝ}
    (ht : t ≤ 1) (hv : v ≤ 1)
    (hA : A = 0 ∨ 1 ≤ Angle.mass A)
    (hp : Paid K t (test A u) v)
    (hs : test A u + reserve K m ≤ high K R m (Angle.mass A)) :
    t + reserve K (m+1) ≤ 2 * high K R m (Angle.mass A) + 4/(K:ℝ)^2400 := by
  rw [reserve,ite_eq_right (Nat.succ_ne_zero m)]
  by_cases hm : m = 0
  · subst m
    simp only [high,pow_zero,sub_self,zero_mul,one_mul,add_zero]
    rcases hA with hA|hA
    · have hz : test A u = 0 := by simp [hA,test]
      have he := (hp.low hz).trans (mul_le_of_le_one_right (by positivity) hv)
      simp only [div_eq_mul_inv] at he ⊢
      linarith only [he,Angle.mass_nn A]
    have ho : 0 ≤ 1/(K:ℝ)^2400 := by positivity
    simp only [div_eq_mul_inv] at ho ⊢
    linarith only [ht,hA,ho]
  rw [reserve,ite_eq_right hm] at hs
  have he := hp.high.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hv))
  simp only [div_eq_mul_inv] at he hs ⊢
  linarith only [he,hs]

end LogRank.CanopyFree
