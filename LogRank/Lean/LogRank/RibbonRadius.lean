module

public import LogRank.RibbonSchedule

/-! Each injected squared radius costs only the sixth power of the inverse precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

def energy (B s j : ℕ) := (B:ℝ)^1634*((s:ℝ)^789)^j

theorem inject (h : Parameters k s B) (j : ℕ) :
    ((2*k:ℕ):ℝ)*(Jet.SharpCross.cutScale ((B^17)^16))^2 ≤ energy B s j := by
  have hl : 2*k ≤ B := (show 2*k ≤ s by have := h.scale; omega).trans h.param
  have hs : 1 ≤ s := by have := h.two; omega
  unfold energy
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hs : (1:ℝ) ≤ s))))
  have h₃ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by have := h.small;omega)
  rw [Jet.SharpCross.cutScale,mul_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hl)
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity) (by positivity))
  rw [← pow_succ',← pow_succ']

theorem last (h : Parameters k s B) : energy B s (3*k) = (B:ℝ)^4001 := by
  have ht : ((s:ℝ)^789)^(3*k) = (B:ℝ)^2367 := by
    rw [h.power,Nat.cast_pow,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [energy,ht,← pow_add]

variable [Fintype Z] [Fintype V] {w : Z → ℕ}
  {z : X → Z → ℝ} {z' : X → V → ℝ} {T U : X → Finset Y}

def FitsAt (f : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (B s j a K G C : ℕ) : Prop :=
  1 ≤ G ∧ RangeOK w G ∧ Width (B^17) C w z ∧ (∀ x, (T x).Nonempty) ∧
    (∀ x, en (z x) ≤ energy B s j) ∧ ∀ x, ∀ y ∈ T x, Grade.Fits f z w (B^32) a K G x y

theorem lift_price (h : Parameters k s B) (hz : ∀ x, en (z x) ≤ energy B s j)
    (hl : ∀ x, en (z' x) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (z x)+(↑(2*k):ℝ)*(Jet.SharpCross.cutScale ((B^17)^16))^2)) (x : X) :
    en (lift s z' x) ≤ energy B s (j+1) := by
  change en ((s:ℝ)^132 • ((s:ℝ)^262 • z' x)) ≤ _
  rw [Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hz x) (inject h j)) (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ energy B s j := by unfold energy;positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right h.factor hp)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
    (by positivity)).trans_eq
  rw [energy,energy,pow_succ _ j]
  ring

end LogRank.Ribbon
