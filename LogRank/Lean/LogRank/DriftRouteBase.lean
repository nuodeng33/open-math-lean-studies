module

public import LogRank.FoldWord
public import LogRank.DriftFrame

/-! A route keeps the initial letters, their weights, and the induced word matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Matrix Jet Grade Square
open scoped Classical

variable {X Z V : Type} {d G j : ℕ} {γ β S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

def Route (w : Z → ℕ) (z : X → Z → ℝ) (u : V → ℕ) (z' : X → V → ℝ)
    (U : Matrix (Key V d) (Key Z d) ℝ) (β : ℝ) (j : ℕ) : Prop :=
  ∃ ι : Z ↪ V, (∀ a, u (ι a) = w a) ∧
    (∀ x a, z' x (ι a) = β^j * z x a) ∧ U = Fold.inject d ι

theorem Route.ident (w : Z → ℕ) (z : X → Z → ℝ) (β : ℝ) (d : ℕ) :
    Route (d := d) w z w z 1 β 0 := by
  refine ⟨Function.Embedding.refl Z,fun _ => rfl,?_,(Fold.inject_refl d Z).symm⟩
  intro x a
  rw [pow_zero,one_mul]
  rfl

theorem Route.step [Fintype Z] {R : X → Op Z d}
    {U : Matrix (Key V d) (Key (W Z d) d) ℝ}
    (h : Route (Grade.next w G) (enlarge w G z γ β R S) u z' U β j) :
    Route w z u z' (U * J Z d) β (j+1) := by
  obtain ⟨ι,hw,hz,hu⟩ := h
  let inc : Z ↪ W Z d := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨inc.trans ι,fun a => hw (.inl a),?_,?_⟩
  · intro x a
    change z' x (ι (.inl a)) = _
    rw [hz,pow_succ,mul_assoc]
    rfl
  have he : J Z d = Fold.inject d inc := by
    ext a b
    have hh : Fold.along d inc b = old b := rfl
    by_cases ha : a = old b <;> simp [J,Fold.inject,hh,ha]
  rw [hu,Fold.inject_trans,he]

end LogRank.Drift
