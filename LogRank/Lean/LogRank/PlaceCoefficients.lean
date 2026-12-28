module

public import LogRank.IterateCharts

/-! Place coefficients injectively into a larger set of coordinates. -/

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


def place (p : I ↪ Z) (f : I → ℝ) := Function.extend p f (0 : Z → ℝ)

omit [Fintype I] [Fintype Z] in
theorem place_at (p : I ↪ Z) (f : I → ℝ) (i : I) : place p f (p i) = f i :=
  p.injective.extend_apply _ _ _

omit [Fintype I] [Fintype Z] in
theorem place_out (p : I ↪ Z) (f : I → ℝ) {u : Z} (h : u ∉ Set.range p) :
    place p f u = 0 := Function.extend_apply' _ _ _ h

theorem en_place (p : I ↪ Z) (f : I → ℝ) : en (place p f) = en f := by
  rw [en_sum,en_sum]
  symm
  apply Fintype.sum_of_injective p p.injective
  · intro a ha
    rw [place_out _ _ ha,zero_pow (by decide : 2 ≠ 0)]
  intro a
  rw [place_at]

theorem dot_place (p : I ↪ Z) (u : Z → ℝ) (f : I → ℝ) :
    u ⬝ᵥ place p f = (u ∘ p) ⬝ᵥ f := by
  rw [dotProduct,dotProduct]
  symm
  apply Fintype.sum_of_injective p p.injective
  · intro a ha
    rw [place_out _ _ ha,mul_zero]
  intro a
  rw [place_at]
  rfl

def letter (Z : Type) : Z ↪ Key Z 1 where
  toFun i := ⟨[i],le_rfl⟩
  inj' := by
    intro a b h
    have he := congrArg (fun x : Key Z 1 => x.val) h
    change [a] = [b] at he
    simpa using he

theorem no_letter (Z : Type) : empty Z 1 ∉ Set.range (letter Z) := by
  rintro ⟨i,h⟩
  have he := congrArg (fun x : Key Z 1 => x.val) h
  exact List.cons_ne_nil _ _ he

theorem read_letters (u v : Z → ℝ) :
    Jet.eval u ⬝ᵥ place (letter Z) v = u ⬝ᵥ v := by
  have he : (Jet.eval (d := 1) u ∘ letter Z) = u := by
    funext a
    change ([a].map u).prod = u a
    simp
  rw [dot_place,he]

end LogRank.Rounds
