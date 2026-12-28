module

public import LogRank.GapSchedule
public import Mathlib.Data.Nat.Log

/-! Sharp logarithmic schedule for degree-two Hankel insertions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

/-- Optimal growth for linear energy, with a single additive allowance for all sizes. -/
theorem linear_iff_clog (g : ℕ → ℕ → ℕ) :
    LinearPrice g ↔ ∃ b : ℕ, ∀ m n : ℕ, Nat.clog 256 (min m n) ≤ b + g m n := by
  rw [linear_iff]
  constructor
  · rintro ⟨K,_,h⟩
    obtain ⟨t,ht⟩ := exists_nat_gt K
    refine ⟨Nat.clog 256 t,fun m n => (Nat.clog_le_iff_le_pow (by decide)).2 ?_⟩
    rw [pow_add]
    have hs := Nat.le_pow_clog (b := 256) (by decide) t
    have hk : K ≤ (256:ℝ) ^ Nat.clog 256 t := ht.le.trans (by exact_mod_cast hs)
    have hu := (h m n).trans (mul_le_mul_of_nonneg_right hk (by positivity))
    exact_mod_cast hu
  rintro ⟨b,h⟩
  refine ⟨256 ^ b,by positivity,?_⟩
  intro m n
  have hl := (Nat.clog_le_iff_le_pow (b := 256) (by decide)).1 (h m n)
  rw [pow_add] at hl
  exact_mod_cast hl

theorem logarithmic : LinearPrice (fun m n => Nat.clog 256 (min m n)) :=
  (linear_iff_clog _).2 ⟨0,fun _ _ => by simp⟩

/-- Even boundedness on the diagonal alone contradicts a uniform linear price. -/
theorem unbounded {g : ℕ → ℕ → ℕ} (hg : LinearPrice g) (L : ℕ) :
    ∃ t, L < g t t := by
  obtain ⟨b,h⟩ := (linear_iff_clog g).1 hg
  let t := 256 ^ (b+L) + 1
  refine ⟨t,?_⟩
  have hk := h t t
  rw [min_self] at hk
  by_contra! hbad
  have hl := (Nat.clog_le_iff_le_pow (b := 256) (by decide)).1
    (hk.trans (Nat.add_le_add_left hbad b))
  exact Nat.not_succ_le_self _ hl

end LogRank.Gap
