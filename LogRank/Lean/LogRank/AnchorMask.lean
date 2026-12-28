module

public import LogRank.FeaturePrices

/-! Read 1 at the anchor and 0 whenever the Boolean output differs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


variable {g : X → Y → Bool}

def maskFor (a : ℝ) (f : Key Z k → ℝ) := Jet.one Z k + (a/2) • f

theorem sign_one (g : X → Y → Bool) (x : X) (y : Y) :
    (Paths.signed g x y / 2)^2 ≤ 1 := by
  cases h : g x y <;> norm_num [Paths.signed,h]

theorem mask_cost {a : ℝ} (ha : (a/2)^2 ≤ 1) (f : Key Z k → ℝ) :
    en (maskFor a f) ≤ 2 * (1 + en f) := by
  apply (en_add _ _).trans
  have he : en (Jet.one Z k) = 1 := by rw [en,one_dot,empty_one]
  rw [he,Square.en_factor]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_left (en_nn _) ha)) (by norm_num)

theorem mask_value {f : Key Z k → ℝ} {x i : X} {y : Y}
    (h : Jet.eval (z i-z x) ⬝ᵥ f = Paths.signed g i y - Paths.signed g x y) :
    Jet.eval (z i-z x) ⬝ᵥ maskFor (Paths.signed g x y) f =
      if g i y = g x y then 1 else 0 := by
  rw [maskFor,dotProduct_add,dotProduct_smul,smul_eq_mul,h,
    dotProduct_comm _ (Jet.one Z k),one_dot,eval_empty]
  cases hi : g i y <;> cases hx : g x y <;> norm_num [Paths.signed,hi,hx]

end LogRank.Rounds
