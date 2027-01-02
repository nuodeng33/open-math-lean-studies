module

public import LogRank.FoldTrial

/-! Prepare just the original rows of the old target, but preserve every suffix column in it. -/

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

def aim (P : Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (u : V → ℕ) (z' : X → V → ℝ)
    (x : X) (e : Z ↪ V) (p : Key Z n → ℝ) :=
  (inject d e)ᵀ * P.act u (ray (fit W a₀ u z' x e p))

theorem aim_le (P : Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (u : V → ℕ) (z' : X → V → ℝ)
    (x : X) (e : Z ↪ V) (p : Key Z n → ℝ) :
    Angle.mass (aim P W a₀ u z' x e p) ≤ 1 :=
  (mass_restrict (inject_short d e) _).trans ((P.small _ _).trans (ray_le _))

theorem retarget {s : L → ℕ} {r : X → L → ℝ}
    (e : Z ↪ V) (g : Z ↪ I) (i : V ↪ L) (j' : I ↪ L)
    (hi : ∀ a, s (i a) = u a) (hj : ∀ a, s (j' a) = v a)
    (hri : ∀ x a, r x (i a) = z' x a) (hrj : ∀ x a, r x (j' a) = q x a)
    (he : e.trans i = g.trans j')
    (hp : (inject d j')ᵀ * inject d i = inject d g * (inject d e)ᵀ)
    (ht : Restricted v G q x (inject d g *ᵥ f) θ D K j
      (inject d g * aim P W a₀ u z' x e p))
    (h₀ : 0 < size (fit W a₀ s r x (e.trans i) p))
    (h₁ : ρ * size (fit W a₀ u z' x e p) ≤ size (fit W a₀ s r x (e.trans i) p)) :
    Tested s G r x (inject d (e.trans i) *ᵥ f) θ D K j ρ
      (P.act s (ray (fit W a₀ s r x (e.trans i) p))) := by
  let v₀ := ray (fit W a₀ u z' x e p)
  let v₁ := ray (fit W a₀ s r x (e.trans i) p)
  have ha : Angle.mass (P.act s v₁ - P.act s (inject n i *ᵥ v₀)) ≤ 2*(1-ρ) :=
    (P.close s _ _).trans (angle_le i _ _ (fit_pair e i hi hri W a₀ x p) h₀ h₁)
  have heq : (inject d j')ᵀ * P.act s (inject n i *ᵥ v₀) =
      inject d g * aim P W a₀ u z' x e p * (inject h i)ᵀ := by
    rw [P.lift i hi,← Matrix.mul_assoc,← Matrix.mul_assoc,hp]
    unfold aim v₀
    simp only [Matrix.mul_assoc]
  have hfit := ht.tested j' hj hrj (inject_short h i) heq ha
  rw [mulVec_mulVec,← inject_trans,← he] at hfit
  exact hfit

end LogRank.Fold
