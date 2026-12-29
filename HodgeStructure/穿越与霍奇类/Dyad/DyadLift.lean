import Mathlib.Data.Nat.Factorization.Basic
import DyadFinite

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {C L : Type} [AddCommGroup C] [AddCommGroup L]
variable {U : C →+ L} {v : ℕ → L} {A : C} {t : ℕ → C}

structure Lift (U : C →+ L) (v : ℕ → L) (A : C) (t : ℕ → C) : Prop where
  first : U A = (2:ℕ) • v 0
  step : ∀ n, U (t n) = v n - (2:ℕ) • v (n+1)

def partialSum (t : ℕ → C) : ℕ → C
  | 0 => 0
  | n+1 => partialSum t n + (2:ℕ)^n • t n

theorem compat (t : ℕ → C) (n : ℕ) :
    partialSum t (n+1) - partialSum t n = (2:ℕ)^n • t n := by
  rw [partialSum,add_sub_cancel_left]

theorem approximation (h : Lift U v A t) (n : ℕ) :
    U (partialSum t n) = v 0 - (2:ℕ)^n • v n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,map_add,ih,map_nsmul,h.step,smul_sub,pow_succ,mul_smul]
    abel

theorem allModuli (h : Lift U v A t) {M : ℕ} (hm : M ≠ 0) :
    ∃ c y, U c = v 0 - M • y := by
  obtain ⟨n,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  obtain ⟨z,hz⟩ := hb
  refine ⟨b • partialSum t n - z • A, v n, ?_⟩
  rw [map_sub,map_nsmul,map_nsmul,approximation h,h.first,smul_sub,← mul_smul,
    ← mul_smul,mul_comm b, hz,add_smul,one_smul,mul_comm z]
  abel

end Dyad
