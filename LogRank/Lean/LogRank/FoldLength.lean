module

public import LogRank.FoldWitness

/-! Each failure either preserves a previous certificate or reduces the length geometrically. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (regularizer penalty coefficient reserve)
variable {ρ θ : ℝ} {a₀ : ℕ → ℝ} {v : I → ℕ} {q : X → I → ℝ}
    {g : X → Y → Bool} {T T' : X → Finset Y} {y : Y}
    {e : Z ↪ V} {P : Guide n d h} {p : Key Z n → ℝ} {f : Key Z d → ℝ}

def Progress (P : Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (u : V → ℕ) (G : ℕ)
    (z' : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ)
    (f : Key Z d → ℝ) (θ D : ℝ) (K j : ℕ) (ρ : ℝ) (t : ℕ) : Prop :=
  size (fit W a₀ u z' x e p) ≤ ρ^t * size p ∨
    Found P W a₀ u G z' x e p f θ D K j ρ

theorem start (P : Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (u : V → ℕ) (G : ℕ)
    (z' : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ)
    (f : Key Z d → ℝ) (θ D : ℝ) (K j : ℕ) (ρ : ℝ) :
    Progress P W a₀ u G z' x e p f θ D K j ρ 0 :=
  Or.inl (by rw [pow_zero,one_mul]; exact fit_le ..)

theorem Progress.step {s : L → ℕ} {r : X → L → ℝ}
    (hc : Progress P W a₀ u G z' x e p f θ D K j ρ t)
    (hρ : 0 ≤ ρ)
    (g : Z ↪ I) (i : V ↪ L) (j' : I ↪ L)
    (hi : ∀ a, s (i a) = u a) (hj : ∀ a, s (j' a) = v a)
    (hri : ∀ x a, r x (i a) = z' x a) (hrj : ∀ x a, r x (j' a) = q x a)
    (he : e.trans i = g.trans j')
    (hp : (inject d j')ᵀ * inject d i = inject d g * (inject d e)ᵀ)
    (ht : Restricted v G q x (inject d g *ᵥ f) θ D K j
      (inject d g * aim P W a₀ u z' x e p)) :
    Progress P W a₀ s G r x (e.trans i) p f θ D K j ρ (t+1) := by
  rcases hc with h|h
  · let a := fit W a₀ s r x (e.trans i) p
    by_cases ha : size a ≤ ρ^(t+1) * size p
    · exact Or.inl ha
    have hb := not_le.mp ha
    have h₀ : 0 < size a := lt_of_le_of_lt (mul_nonneg (pow_nonneg hρ _) (size_nn _)) hb
    have h₁ : ρ * size (fit W a₀ u z' x e p) ≤ size a := by
      rw [pow_succ',mul_assoc] at hb
      exact (mul_le_mul_of_nonneg_left h hρ).trans hb.le
    exact Or.inr (found_now h₀ (retarget e g i j' hi hj hri hrj he hp ht h₀ h₁))
  exact Or.inr (h.lift i hi hri)

end LogRank.Fold
