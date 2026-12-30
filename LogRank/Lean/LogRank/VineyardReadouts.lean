module

public import LogRank.VineyardCount
public import LogRank.VineyardVariance

/-! Consequences for all actual columns on one choice of rows. No common rule for choosing the center or the auxiliary features is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S : Finset X}

/-- These inequalities apply to a single target. The input sample and the coordinate
system will be chosen before the target. -/
structure Bounds (z : X → I → ℝ) (D : ℕ) (r θ : ℝ) (S : Finset X)
    (f : X → ℝ) : Prop where
  joint : ∀ (K : Type) [Fintype K] (B : Fin D → X → K → ℝ),
    (∀ i x, en (B i x) ≤ 1) → ∀ (a : I → ℝ) (u : Joint I K D → ℝ) (c : ℝ),
      (Fintype.card X:ℝ) ≤ 27/8 * (θ^4*en a + θ^2*en u) * Fintype.card X +
        24*r * error S f (fun x => c + z x ⬝ᵥ a + (tensor D θ z B *ᵥ u) x)
  weighted : ∀ (o : I → ℝ), en o ≤ 1 → ∀ (c : ℝ) (F : Series I),
    (Fintype.card X:ℝ) ≤ 891/4 * θ^4 * weight D F * Fintype.card X +
      24*r * error S f (prediction D z c o F)
  unweighted : (1+2*θ)^D ≤ 4 → ∀ (o : I → ℝ), en o ≤ 1 → ∀ (c : ℝ) (F : Series I),
    (Fintype.card X:ℝ) ≤ 868 * θ^4 * ((D:ℝ)+1)^5 * size D F * Fintype.card X +
      24*r * error S f (prediction D z c o F)

theorem Prepared.bounds [Nonempty X] (h : Prepared z D r θ S)
    {f : X → ℝ} (hf : Trace z S f) (ht : θ ≤ 1/8) : Bounds z D r θ S f :=
  ⟨fun _ _ _ hb => h.joint_price hf hb,fun _ ho c F => h.weighted hf ht c ho F,
    fun hD _ ho c F => h.polynomial hf hD c ho F⟩

def Estimates (z : X → I → ℝ) (D : ℕ) (r θ : ℝ) (S : Finset X) :=
  (∃ (L : Matrix X (Joint I Unit D) ℝ) (T : Finset X), Shared z S (powers D θ z) L ∧
    T ⊆ S ∧ (Fintype.card X:ℝ) ≤ 4*T.card ∧ (∀ x ∈ T, en (L x) ≤ 8) ∧
    Linearization D θ z S L) ∧
  (∀ (o : I → ℝ), en o ≤ 1 → ∀ (c : ℝ) (F : Series I),
    ∃ t : ℝ, r * (∑ x, (prediction D z c o F x - t)^2) ≤ 260 * Fintype.card X * weight D F) ∧
  ∀ f, Trace z S f → Bounds z D r θ S f

theorem Prepared.estimates [Nonempty X] (h : Prepared z D r θ S)
    (ht : θ ≤ 1/8) : Estimates z D r θ S :=
  ⟨h.uniform ht,fun _ ho c F => h.variance ht c ho F,fun _ hf => h.bounds hf ht⟩

theorem from_rank [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ k) (hs : Scale (budget k) θ n)
    (ht : θ ≤ 1/8) (D : ℕ) :
    ∃ (U : Finset X) (I : Type) (_ : Fintype I) (z : ↥U → I → ℝ) (S : Finset ↥U),
      Model f k n D θ U z S ∧ (Fintype.card X:ℝ) ≤ 2*fee k n D θ*S.card ∧
      Estimates z D (budget k) θ S ∧
      ∀ y ∉ exceptions f S, Bounds z D (budget k) θ S (reading f U y) := by
  obtain ⟨U,I,iI,u,V,h⟩ := select f hr hs D
  let _ := h.pop.to_subtype
  have he := h.ready.estimates ht
  exact ⟨U,I,iI,u,V,h,h.rows,he,fun _ hy => he.2.2 _ (h.trace hy)⟩

end LogRank.Vineyard
