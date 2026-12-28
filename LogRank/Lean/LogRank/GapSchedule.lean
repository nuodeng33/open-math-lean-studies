module

public import LogRank.GapWitness

/-! A uniform characterization of the gap schedules that have linear energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

/-- Linear energy, uniformly over all finite alphabets and all actual positive moments. -/
def LinearPrice (g : ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n i : ℕ) {X Z : Type} [Fintype X] [Fintype Z]
    (z : X → Z → ℝ) (x : X) (v : Key Z 2 → ℝ), en v ≤ 1 → v ∈ positive z x →
    ∀ p : Inputs (Fin m) (Fin n) (Key Z 2) (Key Z 2) → ℝ, SymInput p →
      energy (fun _ => Exchange.pair v i (g m n)) p ≤ C * (m+n:ℝ) * en p

def Enough (g : ℕ → ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, (↑(min m n):ℝ) ≤ K * 256^(g m n)

variable {g : ℕ → ℕ → ℕ}

private theorem upper_numbers {m n : ℕ} {K U : ℝ}
    (hK : 0 < K) (hU : 0 < U) (h : (↑(min m n):ℝ) ≤ K*U) :
    (m:ℝ) * (1 + (n:ℝ)/U) ≤ (1+K) * (m+n:ℝ) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hmn : (m:ℝ)*n ≤ K*U*((m:ℝ)+n) := by
    rcases le_total m n with hle|hle
    · rw [min_eq_left hle] at h
      exact mul_le_mul h (le_add_of_nonneg_left hm) hn (by positivity)
    rw [min_eq_right hle] at h
    rw [mul_comm]
    exact mul_le_mul h (le_add_of_nonneg_right hn) hm (by positivity)
  rw [mul_add,← mul_div_assoc,add_mul,mul_one,one_mul]
  exact add_le_add (le_add_of_nonneg_right hn)
    ((div_le_iff₀ hU).mpr (hmn.trans_eq (mul_right_comm ..)))

theorem from_enough (h : Enough g) : LinearPrice g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨1+K,by positivity,?_⟩
  intro m n i X Z _ _ z x v _ _ p hp
  apply (upper v i (g m n) hp).trans
  rw [Fintype.card_fin,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (upper_numbers hk (by positivity) (h m n)) (en_nn p)

private theorem lower_numbers (m n : ℕ) (C U : ℝ) (hc : 0 < C) (hu : 0 < U)
    (h : (m:ℝ)*(n+1:ℝ)/(169*U) ≤ C*(m+n:ℝ)) :
    (↑(min m n):ℝ) ≤ 338*C*U := by
  rw [div_le_iff₀ (by positivity)] at h
  by_cases hz : m+n = 0
  · rw [show m = 0 by omega,min_eq_left (Nat.zero_le _),Nat.cast_zero]
    positivity
  have hp : 0 < (m+n:ℝ) := by exact_mod_cast (by omega : 0 < m+n)
  apply le_of_mul_le_mul_right _ hp
  have ht : (↑(min m n):ℝ)*(m+n:ℝ) ≤ 2*(m:ℝ)*n := by
    rw [mul_add]
    have h₁ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_right m n) : (↑(min m n):ℝ) ≤ n) (Nat.cast_nonneg (α := ℝ) m)
    have h₂ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_left m n) : (↑(min m n):ℝ) ≤ m) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h₁,h₂]
  linarith only [ht,h,Nat.cast_nonneg (α := ℝ) m]

theorem necessary (h : LinearPrice g) : Enough g := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨338*C,by positivity,?_⟩
  intro m n
  obtain ⟨v,p,hv,hm,hp,hn,h₁⟩ := lower (Fin m) (Fin n) (g m n)
  rw [Fintype.card_fin,Fintype.card_fin] at h₁
  have hu := h m n 0 point none v hv hm p hp
  rw [hn,mul_one] at hu
  exact lower_numbers m n C _ hc (by positivity) (h₁.trans hu)

theorem linear_iff (g : ℕ → ℕ → ℕ) : LinearPrice g ↔ Enough g :=
  ⟨necessary,from_enough⟩

end LogRank.Gap
