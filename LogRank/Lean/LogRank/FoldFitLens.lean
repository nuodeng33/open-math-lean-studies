module

public import LogRank.FoldFitSource
public import LogRank.FoldSeries

/-! Evaluation in the two physical scales and projection of an arbitrary source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Rounds
open scoped Classical

variable {X Z V : Type} [Fintype Z] [Fintype V] {d n G : ℕ}
    {w : Z → ℕ} {u : V → ℕ} {a : ℕ → ℝ} {c : ℝ} {f : Key Z d → ℝ}

theorem source_eval (hd : d ≤ n) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (w : Z → ℕ) (z : X → Z → ℝ) (x i : X) (f : Key Z d → ℝ) :
    Jet.eval (lens a w (c • z) i - lens a w (c • z) x) ⬝ᵥ source n w a c f =
      Jet.eval (z i - z x) ⬝ᵥ f := by
  have hr : ∀ l, 1 ≤ (a ∘ w) l := fun l => ha (w l)
  have he : lens a w (c • z) = inflate (a ∘ w) (c • z) := rfl
  rw [source,he,dotProduct_comm,pairing_lift hd,attenuate_eval hr,
    Pi.smul_apply,Pi.smul_apply,← smul_sub,dotProduct_comm,adjoint,damp_symm]
  change (damp Z d c *ᵥ Jet.eval (c • (z i-z x))) ⬝ᵥ f = _
  rw [damp_eval (zero_lt_one.trans_le hc).ne']

omit [Fintype V] in
theorem lens_scale (a : ℕ → ℝ) (c D : ℝ) (u : V → ℕ) (z : X → V → ℝ) :
    lens (fun l => a l * (c*D)) u z = lens a u (c • (D • z)) := by
  funext i l
  simp only [lens,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem fit_mem (G : ℕ) (a : ℕ → ℝ) (c D : ℝ) (u : V → ℕ)
    (z : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ) :
    fit G (fun l => a l * (c*D)) u z x e p ∈ broad u G (lens a u (c • (D • z))) x := by
  rw [fit,lens_scale]
  exact E₀_mem _ _ _ _ _

theorem ray_mem (G : ℕ) (a : ℕ → ℝ) (c D : ℝ) (u : V → ℕ)
    (z : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ) :
    ray (fit G (fun l => a l * (c*D)) u z x e p) ∈ broad u G (lens a u (c • (D • z))) x :=
  Submodule.smul_mem _ _ (fit_mem G a c D u z x e p)

theorem fit_dot (G : ℕ) (a : ℕ → ℝ) (u : V → ℕ)
    (z : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ) :
    size (fit G a u z x e p) =
      (inject n e *ᵥ p) ⬝ᵥ ray (fit G a u z x e p) := by
  have hv : ray (fit G a u z x e p) ∈ broad u G (lens a u z) x :=
    Submodule.smul_mem _ _ (E₀_mem u G (lens a u z) x (inject n e *ᵥ p))
  rw [← ray_dot (fit G a u z x e p),dotProduct_comm,
    dotProduct_comm (inject n e *ᵥ p)]
  exact E₀_dot u G (lens a u z) x hv _

end LogRank.Fold
