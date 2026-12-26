module

public import TensorFrontiers.TR10.Cubic.Normalize.Localize

/-! Outside-star vectors in the restricted quadratic kernel are evaluations plus the specified variation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {c A : κ → ℂ} {V : Submodule ℂ (α → ℂ)}
    {S : Finset κ} {N : Finset α} {i : α}

/-- There is either no additional edge or one distinguished edge where
the relation specified by A has a nonzero entry. -/
def Defect (p : κ → α → ℂ) (c A : κ → ℂ) (S : Finset κ) (N : Finset α) : Prop :=
  (∀ i ∈ N, ∀ j ∈ N, shares p i j → pairedOn p S i j) ∨
  ∃ a b, VanishesOff p c A N ∧ squareMap p c A a b ≠ 0 ∧
    ∀ i ∈ N, ∀ j ∈ N, shares p i j → ¬ pairedOn p S i j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a)

omit [DecidableEq κ] [DecidableEq α] in
theorem adjusted_stress (ht : Tetra p V)
    (hd : Defect p c A S N) {y : κ → ℂ}
    (hy : VanishesOff p c y N) :
    ∃ b : ℂ, squareMap p c (y - b • A) ∈ stresses p S V := by
  have hremove : ∃ b : ℂ, VanishesOff p c (y - b • A) N ∧
      ∀ j ∈ N, ∀ k ∈ N, shares p j k → ¬ pairedOn p S j k →
        squareMap p c (y - b • A) j k = 0 := by
    rcases hd with h|⟨u, v, hA, hv, hm⟩
    · refine ⟨0, by simpa using hy, fun j hj k hk he hn => ?_⟩
      exact (hn (h j hj k hk he)).elim
    let b := squareMap p c y u v / squareMap p c A u v
    have hb : squareMap p c (y - b • A) u v = 0 := by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, show b = _ from rfl, div_mul_cancel₀ _ hv, sub_self]
    refine ⟨b, ?_, ?_⟩
    · intro j hj k
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hy j hj k, hA j hj k, mul_zero, sub_zero]
    intro j hj k hk he hn
    rcases hm j hj k hk he hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hb
    exact (square_sym _ _ _ _ _).trans hb
  obtain ⟨b, hb, hm⟩ := hremove
  obtain ⟨hrow, hedge⟩ := ht.properties (as_squares p c (y - b • A))
  refine ⟨b, hrow, square_sym _ _ _, ?_⟩
  intro j k hnot
  by_cases hj : j ∈ N
  · by_cases hk : k ∈ N
    · by_contra hn
      exact hn (hm j hj k hk (hedge j k hn) hnot)
    exact (square_sym _ _ _ _ _).trans (hb k hk j)
  exact hb j hj k

omit [DecidableEq κ] [DecidableEq α] in
theorem star_image_le (ht : Tetra p V) (c : κ → ℂ) (S : Finset κ) :
    LinearMap.range (starSquares p c S) ≤ stresses p S V := by
  rintro _ ⟨x, rfl⟩
  let y := pad S x
  obtain ⟨hrow, _⟩ := ht.properties (as_squares p c y)
  refine ⟨hrow, square_sym p c y, ?_⟩
  intro j k hn
  change squareMap p c (pad S x) j k = 0
  rw [squareMap_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : t ∈ S
  · by_cases hj : p t j = 0
    · simp [hj]
    have hk : p t k = 0 := not_not.mp fun e => hn ⟨t,h,hj,e⟩
    simp [hk]
  simp [pad_out _ _ _ h]

theorem star_image_eq (ht : Tetra p V) (he : SquareExact p c)
    (h : Region p S N) (ho : Region p Sᶜ (univ.erase i))
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) (hb : Budget p S N) :
    LinearMap.range (starSquares p c S) = stresses p S V := by
  apply Submodule.eq_of_le_of_finrank_le (star_image_le ht c S)
  have ha := star_squares_lower ht he ho hs
  have hd := stress_rank ht h hb
  exact Nat.le_of_add_le_add_right (hd.trans ha)

theorem kernel (ht : Tetra p V) (he : SquareExact p c)
    (h : Region p S N) (ho : Region p Sᶜ (univ.erase i))
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0) (hb : Budget p S N)
    (hE : External p N) (hd : Defect p c A S N)
    {y : κ → ℂ} (hy : NullOutside p c y S) :
    ∃ (b : ℂ) (v : α → ℂ), ∀ t ∉ S, y t = b * A t + p t ⬝ᵥ v := by
  obtain ⟨b, hh⟩ := adjusted_stress ht hd (localize ht h hE hy)
  rw [← star_image_eq ht he h ho hs hb] at hh
  obtain ⟨z, hz⟩ := hh
  have hk : y - b • A - pad S z ∈ LinearMap.ker (squareMap p c) := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hz.symm
  obtain ⟨v, hv⟩ := he hk
  refine ⟨b, v, fun t hnot => ?_⟩
  have ht' := congrFun hv t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pad_out _ _ _ hnot, sub_zero] at ht'
  change p t ⬝ᵥ v = y t - b * A t at ht'
  rw [ht', add_sub_cancel]

end TensorFrontiers.TR10.Cubic.Normalize
