module

public import LogRank.WeaveAll

/-! From ordinary real rank to a simultaneous two-sided product estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

/-- Uniform in the degrees. The sign matrix and both mask ranks refer
to the given input, with no restrictions on the distribution of bits. -/
theorem whole (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b₀ : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧
      (∀ i, a i ⬝ᵥ a i = 1) ∧ (∀ y, b₀ y ⬝ᵥ b₀ y = 1) ∧
      (∀ i y, a i ⬝ᵥ b₀ y = Paths.signed f i y / √(r+1:ℝ)) ∧
      ∀ m n : ℕ, (power a m).rank ≤ (r+2)^m ∧ (power b₀ n).rank ≤ (r+2)^n ∧
        PairBlock.Lift (fun i y => Paths.signed f i y) (power a m) (power b₀ n)
          (max 4 (2*√(r+1:ℝ)/√((m+1:ℝ)*(n+1:ℝ)))) := by
  obtain ⟨I,_,u,v,hd,hc,hf⟩ := pair_chart f hr
  refine ⟨I,inferInstance,u,v,hd,hc.left,hc.right,hf,fun m n =>
    ⟨power_rank u m hd,power_rank v n hd,?_⟩⟩
  rw [mul_div_assoc]
  exact hc.any (by positivity) hf m n

theorem width (h : m*height (r+1) ≤ k) : (r+2)^m ≤ 2^k := by
  have he : r+2 ≤ 2^height (r+1) := lt_two_height _
  apply (Nat.pow_le_pow_left he m).trans
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) h

theorem match_budget (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (hk : 4 ≤ k)
    (hm : m*height (r+1) ≤ k) (hn : n*height (r+1) ≤ k)
    (hp : 4*(r+1) ≤ (m+1)*(n+1)*k^2) : ProductRate.Cheap f k := by
  obtain ⟨I,_,u,v,_,hu,hv,_,hh⟩ := whole f hr
  obtain ⟨hl,hr',h⟩ := hh m n
  refine ⟨_,_,inferInstance,inferInstance,power u m,power v n,
    power_norm hu m,power_norm hv n,hl.trans (width hm),hr'.trans (width hn),
    raise_cost h (max_le (by exact_mod_cast hk) ?_)⟩
  rw [div_le_iff₀ (by positivity),← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm ((k:ℝ)^2)]
  norm_num
  exact_mod_cast hp

end LogRank.Weave
