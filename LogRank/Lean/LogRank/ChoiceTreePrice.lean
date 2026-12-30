module

public import LogRank.ChoiceTreeLevel

/-! A quantitative obstruction at every rank cap and every eligible number of bits below the fourth-power budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

open ParityGrid (exponent critical_eq exp_bounds)

def low (ℓ : ℕ) : ℝ := 4*((ℓ:ℝ)/2048)^exponent
def high (ℓ : ℕ) : ℝ := 204*((ℓ:ℝ)/1024)^exponent

theorem limits (hu : 1024*2^h ≤ ℓ) (hv : ℓ < 2048*2^h) :
    low ℓ ≤ ((4*3^h : ℕ):ℝ) ∧ ((204*3^h : ℕ):ℝ) ≤ high ℓ := by
  have hl : (ℓ:ℝ)/2048 ≤ 2^h := by
    rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hv.le
  have hh : (2:ℝ)^h ≤ (ℓ:ℝ)/1024 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hu
  have he := zero_le_one.trans exp_bounds.1
  unfold low high
  push_cast
  rw [← critical_eq h]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl he) (by norm_num),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh he) (by norm_num)⟩

theorem hardness (hm : 1024 ≤ ℓ) (hr : ℓ ≤ Nat.log 2 r) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 8*height (commMatrix f).rank ∧
      low ℓ ≤ detCommComplexity f ∧
      (detCommComplexity f:ℝ) ≤ height r + high ℓ ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k : ℕ, 2^ℓ*k^4 ≤ r → ∀ b : ℕ, (b:ℝ) ≤ low ℓ →
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  obtain ⟨h,hu,hv⟩ := select_level hm
  obtain ⟨X,Y,_,_,_,_,f,h₁,h₂,h₃,h₄,h₅,h₆⟩ := level (hu.trans hr)
  obtain ⟨ha,hb⟩ := limits hu hv
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,h₁,h₂,
    ha.trans (Nat.cast_le.mpr h₃),?_,h₅,?_⟩
  · apply le_trans (by exact_mod_cast h₄ :
      (detCommComplexity f:ℝ) ≤ height r + ((204*3^h:ℕ):ℝ))
    exact add_le_add le_rfl hb
  intro k hk b hz
  have hh : 0 < 2^h := by positivity
  exact h₆ k ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by omega : 408*2^h+132 ≤ ℓ))).trans hk) b (Nat.cast_le.mp (hz.trans ha))

end LogRank.ChoiceTree
