module

public import LogRank.CanopyWashScale

/-! A common linear change on both spaces boosts every pairing and retains at least half the labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

/-- The selected subset and maps may be fixed before the column vectors are supplied. -/
theorem wash_maps (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hA : Contractive A) (hm : 4*c^2*Angle.mass A ≤ δ^2)
    (ht : ∀ i ∈ U, 4*δ < test A (x i)) :
    ∃ V ⊆ U, V.Nonempty ∧ U.card ≤ 2*V.card ∧
      ∃ P B : Matrix H H ℝ,
        (∀ i ∈ V, en (P *ᵥ x i) ≤ 1) ∧
        (∀ v, en v ≤ 1 → (∀ i ∈ U, |x i ⬝ᵥ v| ≤ c) → en (B *ᵥ v) ≤ 1) ∧
        ∀ u v, (P *ᵥ u) ⬝ᵥ (B *ᵥ v) = (1+δ/2)*(1-δ/4)*(u ⬝ᵥ v) := by
  have hp : 0 < δ/(2*c^2) := by positivity
  obtain ⟨P,B,h⟩ := exists_whitening U x hp
  obtain ⟨V,hs,hn,hv,he⟩ := h.select hp hu hx hδ hA (fit_mass hc hm) ht
  refine ⟨V,hs,hn,hv,(1+δ/2) • P,(1-δ/4) • B,?_,?_,?_⟩
  · intro i hi
    rw [smul_mulVec]
    exact fst_unit hδ (he i hi)
  · intro v h₁ h₂
    rw [smul_mulVec]
    exact snd_unit hδ' (h.column hu hc hδ h₁ h₂)
  intro u v
  rw [smul_mulVec,smul_mulVec]
  exact h.factor u v δ

theorem wash_half (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (hy : ∀ j ∈ T, en (y j) ≤ 1) (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hp : ∀ i ∈ U, ∀ j ∈ T, |x i ⬝ᵥ y j| ≤ c)
    (hA : Contractive A) (hm : 4*c^2*Angle.mass A ≤ δ^2)
    (ht : ∀ i ∈ U, 4*δ < test A (x i)) :
    ∃ V ⊆ U, V.Nonempty ∧ U.card ≤ 2*V.card ∧
      ∃ (x' : X → H → ℝ) (y' : Y → H → ℝ),
        (∀ i ∈ V, en (x' i) ≤ 1) ∧ (∀ j ∈ T, en (y' j) ≤ 1) ∧
        ∀ i j, x' i ⬝ᵥ y' j = (1+δ/2)*(1-δ/4)*(x i ⬝ᵥ y j) := by
  obtain ⟨V,hs,hn,hv,P,B,he,hb,h⟩ := wash_maps hu hx hc hδ hδ' hA hm ht
  exact ⟨V,hs,hn,hv,fun i => P *ᵥ x i,fun j => B *ᵥ y j,he,
    fun j hj => hb _ (hy j hj) (fun i hi => hp i hi j hj),fun i j => h _ _⟩

end LogRank.CanopyWash
