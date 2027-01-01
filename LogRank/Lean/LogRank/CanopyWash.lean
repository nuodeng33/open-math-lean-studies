module

public import LogRank.CanopyWashMaps

/-! Covariance renormalization with the same gain for every column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

theorem retained (hδ : δ ≤ 1/4) (h : U.card ≤ 2*V.card) :
    (U.card:ℝ)*δ/2 ≤ V.card := by
  have he : (U.card:ℝ) ≤ 2 * V.card := by exact_mod_cast h
  linarith only [he,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) U.card),
    Nat.cast_nonneg (α := ℝ) U.card]

theorem wash (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (hy : ∀ j ∈ T, en (y j) ≤ 1) (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hp : ∀ i ∈ U, ∀ j ∈ T, |x i ⬝ᵥ y j| = c)
    (hA : Contractive A) (hm : 4*c^2*Angle.mass A ≤ δ^2)
    (ht : ∀ i ∈ U, 4*δ < test A (x i)) :
    ∃ V ⊆ U, V.Nonempty ∧ (U.card:ℝ)*δ/2 ≤ V.card ∧
      ∃ (x' : X → H → ℝ) (y' : Y → H → ℝ),
        (∀ i ∈ V, en (x' i) ≤ 1) ∧ (∀ j ∈ T, en (y' j) ≤ 1) ∧
        ∀ i ∈ V, ∀ j ∈ T, x' i ⬝ᵥ y' j = (1+δ/2)*(1-δ/4)*(x i ⬝ᵥ y j) := by
  obtain ⟨V,hs,hn,hv,x',y',hx',hy',h⟩ :=
    wash_half hu hx hy hc hδ hδ' (fun i hi j hj => (hp i hi j hj).le) hA hm ht
  exact ⟨V,hs,hn,retained hδ' hv,x',y',hx',hy',fun i _ j _ => h i j⟩

theorem wash_all (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (hy : ∀ j, en (y j) ≤ 1) (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hp : ∀ i ∈ U, ∀ j, |x i ⬝ᵥ y j| = c)
    (hA : Contractive A) (hm : 4*c^2*Angle.mass A ≤ δ^2)
    (ht : ∀ i ∈ U, 4*δ < test A (x i)) :
    ∃ V ⊆ U, V.Nonempty ∧ (U.card:ℝ)*δ/2 ≤ V.card ∧
      ∃ (x' : X → H → ℝ) (y' : Y → H → ℝ),
        (∀ i ∈ V, en (x' i) ≤ 1) ∧ (∀ j, en (y' j) ≤ 1) ∧
        ∀ i ∈ V, ∀ j, x' i ⬝ᵥ y' j = (1+δ/2)*(1-δ/4)*(x i ⬝ᵥ y j) := by
  obtain ⟨V,hs,hn,hv,P,B,he,hb,h⟩ := wash_maps hu hx hc hδ hδ' hA hm ht
  exact ⟨V,hs,hn,retained hδ' hv,fun i => P *ᵥ x i,fun j => B *ᵥ y j,he,
    fun j => hb _ (hy j) (fun i hi => (hp i hi j).le),fun i _ j => h _ _⟩

end LogRank.CanopyWash
