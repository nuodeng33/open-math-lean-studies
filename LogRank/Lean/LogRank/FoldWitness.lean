module

public import LogRank.FoldRetarget

/-! A cell may have succeeded earlier than its neighbours. Its witnessed subalphabet embeds into the final alphabet. -/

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

/-- The direction is computed from the normalized least-norm fit in the
same chart where the estimate holds. The suffix dimension is unrestricted. -/
def Found (P : Guide n d h) (W : ℕ) (a₀ : ℕ → ℝ) (u : V → ℕ) (G : ℕ)
    (z' : X → V → ℝ) (x : X) (e : Z ↪ V) (p : Key Z n → ℝ)
    (f : Key Z d → ℝ) (θ D : ℝ) (K j : ℕ) (ρ : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (v : I → ℕ) (q : X → I → ℝ) (g : Z ↪ I) (i : I ↪ V),
    (∀ a, u (i a) = v a) ∧ (∀ x a, z' x (i a) = q x a) ∧ g.trans i = e ∧
    size (fit W a₀ u z' x e p) ≤ size (fit W a₀ v q x g p) ∧
    0 < size (fit W a₀ v q x g p) ∧
    Tested v G q x (inject d g *ᵥ f) θ D K j ρ
      (P.act v (ray (fit W a₀ v q x g p)))

theorem found_now (he : 0 < size (fit W a₀ u z' x e p))
    (hh : Tested u G z' x (inject d e *ᵥ f) θ D K j ρ
      (P.act u (ray (fit W a₀ u z' x e p)))) :
    Found P W a₀ u G z' x e p f θ D K j ρ :=
  ⟨V,inferInstance,u,z',e,Function.Embedding.refl V,fun _ => rfl,fun _ _ => rfl,
    rfl,le_rfl,he,hh⟩

theorem Found.lift (hs : Found P W a₀ u G z' x e p f θ D K j ρ)
    (i : V ↪ I) (hi : ∀ a, v (i a) = u a) (hq : ∀ x a, q x (i a) = z' x a) :
    Found P W a₀ v G q x (e.trans i) p f θ D K j ρ := by
  obtain ⟨A,inst,s,r,g,l,hl,hr,he,hh,hpos,ht⟩ := hs
  refine ⟨A,inst,s,r,g,l.trans i,?_,?_,?_,?_,hpos,ht⟩
  · exact fun a => (hi (l a)).trans (hl a)
  · exact fun x a => (hq x (l a)).trans (hr x a)
  · rw [← he]
    rfl
  exact (size_mono i _ _ (fit_pair e i hi hq W a₀ x p)).trans hh

end LogRank.Fold
