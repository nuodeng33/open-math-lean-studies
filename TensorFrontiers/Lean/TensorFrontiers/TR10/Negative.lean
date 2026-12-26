module

public import TensorFrontiers.TR10.Cubic.Counterexample
public import TensorFrontiers.TR10.Cubic.Compress.Ambient

/-! Compression and the counterexample in every sufficiently large ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10

open Cubic Cubic.Instance

theorem compress_threshold {n m k : ℕ} [NeZero m] (w : Verify.Witness n m)
    (e : Fin k ≃ Fin n ⊕ Fin m) :
    (∀ r, Border (encode e w.data.T) r ↔ m ≤ r) ∧
    ∃ U : Tensor 3 m, Symmetric U ∧ Concise U ∧
      (∀ r, Border U r ↔ m ≤ r) ∧ ¬ SymBorder U m ∧
      (∀ r, SymBorder U r ↔ SymBorder (encode e w.data.T) r) := by
  have h := w.obstruction e
  have hb : Border (encode e w.data.T) (Fintype.card (Fin m)) := by
    rw [Fintype.card_fin]
    exact h.2.1
  have hn : ¬ SymBorder (encode e w.data.T) (Fintype.card (Fin m)) := by
    rw [Fintype.card_fin]
    exact h.2.2
  have hx := w.geometry.compress e h.1 hb hn
  rw [Fintype.card_fin] at hx
  exact hx

/-- The first flattening minor also certifies the exact ordinary border rank.
The concise tensor preserves every symmetric border threshold of the displayed example. -/
theorem exact_separation :
    (∀ r, Border tensor r ↔ 9215 ≤ r) ∧
    ∃ U : Tensor 3 9215, Symmetric U ∧ Concise U ∧
      (∀ r, Border U r ↔ 9215 ≤ r) ∧ ¬ SymBorder U 9215 ∧
      (∀ r, SymBorder U r ↔ SymBorder tensor r) :=
  compress_threshold exampleData coordinates

/-- Every sufficiently large dimension admits a cubic witness at the same threshold. -/
theorem gap {m : ℕ} (hm : 9215 ≤ m) :
    ∃ T : Tensor 3 m, Symmetric T ∧ (∀ r, Border T r ↔ 9215 ≤ r) ∧ ¬ SymBorder T 9215 := by
  obtain ⟨U,hu,_,ho,hs,_⟩ := exact_separation.2
  obtain ⟨T,ht,hb,hy⟩ := Compress.ambient hm hu
  exact ⟨T,ht,fun r => (hb r).symm.trans (ho r),fun h => hs ((hy _).mpr h)⟩

theorem negative {m : ℕ} (hm : 9215 ≤ m) : ¬ Comon 3 m := by
  obtain ⟨T,ht,hb,hs⟩ := gap hm
  exact fun h => hs ((h T ht _).mp ((hb _).mpr le_rfl))

theorem refutes_universal :
    ¬ ∀ d n : ℕ, 3 ≤ d → 2 ≤ n → Comon d n :=
  fun h => negative (m := 9215) le_rfl (h 3 _ le_rfl (by decide))

end TensorFrontiers.TR10
