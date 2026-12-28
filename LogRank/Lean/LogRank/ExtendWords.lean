module

public import LogRank.QuadraticLift

/-! Zero extension in the length bound preserves energy and all evaluations. -/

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


omit [Fintype Z] in
theorem prolong_of (h : k ≤ d) (f : Key Z k → ℝ) (w : Key Z k) :
    Square.prolong f (Square.embed Z h w) = f w := by
  rw [Square.prolong,dite_eq_left (show (Square.embed Z h w).val.length ≤ k from w.property)]
  rfl

omit [Fintype Z] in
theorem prolong_deg (d : ℕ) (f : Key Z k → ℝ) :
    DegreeLE (Square.prolong (D := d) f) k := by
  intro w hw
  rw [Square.prolong,dite_eq_right (not_le.mpr hw)]

theorem prolong_en (h : k ≤ d) (f : Key Z k → ℝ) :
    en (Square.prolong (D := d) f) = en f := by
  symm
  rw [en_sum,en_sum]
  apply Fintype.sum_of_injective (Square.embed Z h) (Square.embed Z h).injective
  · intro a ha
    have hh : k < a.val.length := lt_of_not_ge fun ht => ha ⟨⟨a.val,ht⟩,rfl⟩
    rw [prolong_deg d f a hh,zero_pow (by decide : 2 ≠ 0)]
  intro w
  rw [prolong_of]

theorem prolong_eval (h : k ≤ d) (f : Key Z k → ℝ) (u : Z → ℝ) :
    Jet.eval u ⬝ᵥ Square.prolong (D := d) f = Jet.eval u ⬝ᵥ f := by
  symm
  rw [dotProduct,dotProduct]
  apply Fintype.sum_of_injective (Square.embed Z h) (Square.embed Z h).injective
  · intro a ha
    have hh : k < a.val.length := lt_of_not_ge fun ht => ha ⟨⟨a.val,ht⟩,rfl⟩
    rw [prolong_deg d f a hh,mul_zero]
  intro w
  rw [prolong_of]
  rfl

end LogRank.Rounds
