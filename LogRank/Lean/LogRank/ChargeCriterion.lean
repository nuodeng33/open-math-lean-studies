module

public import LogRank.EntropyTree
public import LogRank.EntropyLower

/-! A uniform charge bound for each color, with no bound on the
number of product terms, is equivalent to deterministic log-rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

theorem pays_of_computes {d : ℕ} (hf : Computes f d) (b : Bool)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y) :
    Pays p q (yes f b) ((d:ℝ)*Real.log 2) := by
  obtain ⟨P,rfl,hd⟩ := hf
  exact (tree_pays hp hq h k P b).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Real.log_nonneg (by norm_num)))

theorem Restrained.protocol_log {d : ℕ} (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (hf : Computes f d) :
    (H:ℝ) ≤ d*Real.log 2 :=
  e.lower hp hq h k hi (pays_of_computes hf b hp hq h k)

def ChargeTest : Prop :=
  ∃ A t : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ),
      Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      Pays p q (yes f b) ((A*height (bitMatrix f).rank^t : ℕ):ℝ)

theorem claim_iff_charge : Claim ↔ ChargeTest := by
  constructor
  · intro hc
    obtain ⟨A,t,h⟩ := claim_iff_polyCost.mp hc
    refine ⟨A,t,fun X Y _ _ _ _ f b p q hp hq h₁ h₂ => ?_⟩
    refine (pays_of_computes (h _ _ f) b hp hq h₁ h₂).mono ?_
    apply mul_le_of_le_one_right (by positivity)
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  rintro ⟨A,t,h⟩
  refine EntropyTest.claim ⟨A+1,t,fun X Y _ _ _ _ f b p q hp hq h₁ h₂ _ hi e => ?_⟩
  have hh := e.lower hp hq h₁ h₂ hi (h _ _ f b p q hp hq h₁ h₂)
  have ht := Nat.cast_le (α := ℝ) |>.mp hh
  have hk : 1 ≤ height (bitMatrix f).rank ^ t := one_le_pow₀ (height_pos _)
  rw [Nat.add_mul] at ht
  omega

end LogRank.Signal
