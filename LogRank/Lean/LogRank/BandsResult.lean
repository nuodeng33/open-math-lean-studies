module

public import LogRank.BandsLower

/-! Necessary and sufficient bounds for nonuniform schedules and reduction of the uniform case. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


/-- Sharp criterion without any restriction on dimensions, degrees or lists of gaps. -/
theorem arrays_iff (g : Schedule) : AllArrays g ↔ Admissible g :=
  ⟨fun h => admissible (cube_price (all_moments h)),all_arrays⟩

theorem moments_iff (g : Schedule) : OnMoments g ↔ Admissible g :=
  ⟨fun h => admissible (cube_price h), fun h => all_moments (all_arrays h)⟩

theorem cube_iff (g : Schedule) : CubePrice g ↔ Admissible g :=
  ⟨admissible,fun h => cube_price (all_moments (all_arrays h))⟩

theorem test_iff (g : Schedule) : AllArrays g ↔ CubePrice g :=
  (arrays_iff g).trans (cube_iff g).symm

def uniform (g : ℕ → ℕ → ℕ) : Schedule := fun m n _ => g m n

theorem reduce_two {g : ℕ → ℕ → ℕ} (h : OnMoments (uniform g)) :
    Gap.LinearPrice g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,?_⟩
  intro m n i X Z _ _ z x v hv hm p hp
  exact h m n i 2 z x v hv hm p hp

theorem of_two {g : ℕ → ℕ → ℕ} (h : Gap.LinearPrice g) :
    Admissible (uniform g) := by
  obtain ⟨K,hk,h⟩ := Gap.necessary h
  refine ⟨1+K,by positivity,?_⟩
  intro m n
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hw : (m:ℝ)*n ≤ K*256^(g m n)*((m:ℝ)+n) := by
    have hu := h m n
    rcases le_total m n with hmn|hnm
    · rw [min_eq_left hmn] at hu
      exact mul_le_mul hu (le_add_of_nonneg_left hm) hn (by positivity)
    rw [min_eq_right hnm] at hu
    rw [mul_comm]
    exact mul_le_mul hu (le_add_of_nonneg_right hn) hm (by positivity)
  have h₁ : (m:ℝ) ≤ (256:ℝ)^(g m n) * (m+n:ℝ) :=
    (le_add_of_nonneg_right hn).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))
  simp only [weight,uniform]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hw,h₁]

/-- For a common gap, degree two already determines the answer in every degree. -/
theorem uniform_iff (g : ℕ → ℕ → ℕ) :
    AllArrays (uniform g) ↔ Gap.LinearPrice g :=
  ⟨fun h => reduce_two (all_moments h),fun h => all_arrays (of_two h)⟩

theorem sharp (g : ℕ → ℕ → ℕ) :
    AllArrays (uniform g) ↔ ∃ b : ℕ, ∀ m n : ℕ, Nat.clog 256 (min m n) ≤ b + g m n :=
  (uniform_iff g).trans (Gap.linear_iff_clog g)

end LogRank.Bands
