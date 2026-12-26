module

public import TensorFrontiers.TR10.Cubic.Compress.Lift

/-! Concise coordinate models of minimal-border-rank symmetric cubics. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

variable {n m : ℕ}

namespace Compress

/-- Restrict to any coordinate basis of the first slice space. Restriction on
all three legs preserves the exact sublevel predicates for both border ranks. -/
theorem image_of_basis {T : Tensor 3 n} (hs : Symmetric T) {row : Fin m → Fin n}
    (hi : LinearIndependent ℂ (flat T ∘ row)) (hd : dimension T ≤ m) :
    Symmetric (select row T) ∧ Concise (select row T) ∧
      (∃ L, liftAll L (select row T) = T) ∧
      (∀ r, Border (select row T) r ↔ Border T r) ∧
      (∀ r, SymBorder (select row T) r ↔ SymBorder T r) := by
  obtain ⟨L,hL⟩ := interpolate hi hd
  have he := hL.lift hs
  exact ⟨select_symmetric hs row, hL.concise hs hi, ⟨L,he⟩, preserves he⟩

/-- Every symmetric cubic has a concise symmetric coordinate restriction in
its first flattening dimension, with identical border ranks at every threshold. -/
theorem image {T : Tensor 3 n} (hs : Symmetric T) (hd : dimension T = m) :
    ∃ row : Fin m → Fin n, Function.Injective row ∧
      Symmetric (select row T) ∧ Concise (select row T) ∧
      (∃ L, liftAll L (select row T) = T) ∧
      (∀ r, Border (select row T) r ↔ Border T r) ∧
      (∀ r, SymBorder (select row T) r ↔ SymBorder T r) := by
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' ℂ (flat T)
  have hfκ : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hi,he]
    exact hd
  let b := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ b,ha.comp b.injective,image_of_basis hs (hi.comp b b.injective) hd.le⟩

end Compress

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {T : Cube ι}
    {p : κ → ι → ℂ} {c : κ → ℂ}

open Compress

/-- Full minor and ordinary upper bound force equality with the slice dimension. -/
theorem Rigid.dimension_eq (h : Rigid T p c) (e : Fin n ≃ ι)
    (hb : Border (encode e T) (Fintype.card κ)) :
    dimension (encode e T) = Fintype.card κ := by
  obtain ⟨row,col,hd⟩ := h.full
  have hi := independent_minor e row col (T := T) hd
  let f := (Fintype.equivFin κ).symm
  exact le_antisymm (dimension_le hb)
    (independent_bound (row := (e.symm ∘ row) ∘ f) (hi.comp f f.injective))

/-- Compress a counterexample with a full first flattening to a concise
counterexample whose ordinary border rank equals its ambient dimension.
Only the minor field of rigidity is needed in this argument. -/
theorem Rigid.compress (h : Rigid T p c) (e : Fin n ≃ ι)
    (hs : Symmetric (encode e T)) (hb : Border (encode e T) (Fintype.card κ))
    (hn : ¬ SymBorder (encode e T) (Fintype.card κ)) :
    (∀ r, Border (encode e T) r ↔ Fintype.card κ ≤ r) ∧
    ∃ U : Tensor 3 (Fintype.card κ), Symmetric U ∧ Concise U ∧
      (∀ r, Border U r ↔ Fintype.card κ ≤ r) ∧ ¬ SymBorder U (Fintype.card κ) ∧
      (∀ r, SymBorder U r ↔ SymBorder (encode e T) r) := by
  have hd := h.dimension_eq e hb
  have hex := exact_border hb hd.ge
  obtain ⟨row,_,hu,hc,_,ho,hsy⟩ := Compress.image hs hd
  exact ⟨hex, select row (encode e T), hu, hc, fun r => (ho r).trans (hex r),
    fun h' => hn ((hsy _).mp h'),hsy⟩

end TensorFrontiers.TR10.Cubic
