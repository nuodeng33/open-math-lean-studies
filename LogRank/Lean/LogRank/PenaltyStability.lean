module

public import LogRank.JointMaximum

/-! Clearing the floor denominator gives stability at exponent D.
The rank penalty has been raised to power (a+1)D to pay for the
largest possible increase of error under restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {a D d : ℕ} {ε : ℝ}

omit [Nonempty X] [Nonempty Y] in
theorem full_cost (f : X → Y → Bool) (d : ℕ) :
    stableCost (block f univ univ) d = stableCost f d :=
  le_antisymm (stableCost_restrict f d (Subtype.val : ↥(univ : Finset X) → X)
    (Subtype.val : ↥(univ : Finset Y) → Y)) (stableCost_restrict (block f univ univ) d
    (fun x : X => (⟨x,mem_univ _⟩ : ↥(univ : Finset X)))
    (fun y : Y => (⟨y,mem_univ _⟩ : ↥(univ : Finset Y))))

theorem comparison {x y u v h k : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hk : 0 ≤ k) (hm : x*v ≤ y*u)
    (he : x*u^a * h^(a+1) ≤ y*v^a * k^(a+1)) :
    x*h ≤ y*k := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero a) (mul_nonneg hy.le hk)
  apply le_of_mul_le_mul_right _ (pow_pos hu a)
  calc
    _ = x*u^a * h^(a+1) * x^a := by rw [mul_pow,pow_succ x,pow_succ h]; ring
    _ ≤ y*v^a * k^(a+1) * x^a := mul_le_mul_of_nonneg_right he (by positivity)
    _ = y*k^(a+1)*(x*v)^a := by rw [mul_pow x]; ring
    _ ≤ y*k^(a+1)*(y*u)^a := by gcongr
    _ = (y*k)^(a+1)*u^a := by rw [mul_pow,mul_pow,pow_succ y,pow_succ k]; ring

theorem Optimum.stable (h : Optimum f b ε a d D univ univ) (hε : 0 < ε) :
    Stable f d D := by
  refine ⟨inferInstance,inferInstance,fun A B => ?_⟩
  by_cases ha : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ha]
  by_cases hb : B.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hb]
  have hh := h A B b ha hb
  rw [full_cost] at hh
  have hm := mass_mono f b hε A B
  rw [mass_rate ha hb,mass_rate univ_nonempty univ_nonempty,mul_comm,
    mul_comm _ (vol univ univ)] at hm
  have ht := comparison (vol_pos ha hb) (vol_pos univ_nonempty univ_nonempty)
    (lt_max_of_lt_left hε) (lt_max_of_lt_left hε) (by positivity) hm hh
  unfold vol at ht
  rw [card_univ,card_univ] at ht
  exact_mod_cast ht

end LogRank.Correlation
