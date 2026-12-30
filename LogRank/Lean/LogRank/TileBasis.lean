module

public import LogRank.TilePrice
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Integer coordinates of a weakly stable subgroup and reduction modulo two. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Tile

open Module

section Stable

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E}

/-- Apply weak stability to one vector. -/
theorem Weak.one_le_norm (h : Weak L) {x : E} (hx : x ∈ L) (hne : x ≠ 0) :
    1 ≤ ‖x‖ := by
  have hs := h (fun _ : Fin 1 => x) (fun _ => hx)
    (linearIndependent_unique_iff.mpr hne)
  simpa only [mass, Matrix.det_fin_one, Matrix.of_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)] using hs

theorem Weak.discrete (h : Weak L) : DiscreteTopology L := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : Metric.ball (0 : L) 1 = {0} := by
    ext x
    rw [mem_ball_zero_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      exact (h.one_le_norm x.property (fun h0 => hne (Subtype.ext h0))).not_gt hx
    · rintro rfl
      simp
  rw [← he]
  exact Metric.isOpen_ball

/-- The real dimension of the span is the rank of the integer subgroup. -/
theorem Weak.dim_eq_int_finrank [FiniteDimensional ℝ E] (h : Weak L) :
    dim L = finrank ℤ L := by
  have hd : DiscreteTopology (Submodule.span ℤ (L : Set E)) := by
    rw [Submodule.span_eq]
    exact h.discrete
  change Set.finrank ℝ (L : Set E) = _
  rw [Real.finrank_eq_int_finrank_of_discrete hd, Set.finrank, Submodule.span_eq]

/-- The integer basis is independent in the original real space. -/
theorem basis [FiniteDimensional ℝ E] (h : Weak L) :
    ∃ b : Basis (Fin (dim L)) ℤ L, LinearIndependent ℝ (fun i => (b i : E)) := by
  have : DiscreteTopology L := h.discrete
  let b := Module.finBasisOfFinrankEq ℤ L h.dim_eq_int_finrank.symm
  have hs : Submodule.span ℤ (Set.range (fun i => (b i : E))) = L := by
    change Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  refine ⟨b, ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    ← Submodule.span_span_of_tower ℤ, hs]
  rfl

end Stable

variable {E : Type} [AddCommGroup E] {L : Submodule ℤ E} {n : ℕ}

/-- Reduction of the integer coordinates has kernel exactly twice the subgroup. -/
theorem parityZMod (b : Basis (Fin n) ℤ L) :
    ∃ π : L →+ (Fin n → ZMod 2), (∀ a : Fin n → ZMod 2, a + a = 0) ∧
      ∀ x : L, π x = 0 → ∃ y : L, x = y + y := by
  let π : L →+ (Fin n → ZMod 2) :=
    { toFun := fun x i => (b.equivFun x i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  refine ⟨π, fun a => funext fun i => CharTwo.add_self_eq_zero (a i), ?_⟩
  intro x hx
  have hd (i : Fin n) : (2 : ℤ) ∣ b.equivFun x i := by
    have hz : (b.equivFun x i : ZMod 2) = 0 := congrFun hx i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b.equivFun x i) 2).mp hz
  obtain ⟨f, hf⟩ := Classical.skolem.mp hd
  refine ⟨b.equivFun.symm f, b.equivFun.injective ?_⟩
  rw [map_add, LinearEquiv.apply_symm_apply]
  exact funext fun i => (hf i).trans (two_mul (f i))

/-- A finite additive group for the parity step of the counting argument. -/
theorem parity (b : Basis (Fin n) ℤ L) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (π : L →+ G),
      (∀ a : G, a + a = 0) ∧ ∀ x : L, π x = 0 → ∃ y : L, x = y + y :=
  ⟨Fin n → ZMod 2, inferInstance, inferInstance, parityZMod b⟩

end LogRank.Tile

