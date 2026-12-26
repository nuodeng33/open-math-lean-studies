module

public import TensorFrontiers.TR10.Rational
public import TensorFrontiers.TR10.Entrywise

/-! The concise separation uses an actual rational coordinate restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10


open Cubic Cubic.Instance

theorem arithmetic_witness (a : Word 3 10643) :
    ∃ x : ℚ, (x : ℂ) = tensor a := by
  exact (RingHom.mem_fieldRange (f := Rat.castHom ℂ)).mp
    (Verify.target_mem (Rat.castHom ℂ).fieldRange exampleData
      (coordinates (a 0)) (coordinates (a 1)) (coordinates (a 2)))

theorem dimension_of_witness {n m k : ℕ} [NeZero m] (w : Verify.Witness n m)
    (e : Fin k ≃ Fin n ⊕ Fin m) : Compress.dimension (encode e w.data.T) = m := by
  have h := w.geometry.dimension_eq e
  rw [Fintype.card_fin] at h
  exact h (w.obstruction e).2.1

/-- A rational concise cubic, with the ordinary rank and a finite
interval for the symmetric rank in the original complex border model. -/
theorem rational_separation :
    ∃ T : Tensor 3 9215, (∀ a, ∃ x : ℚ, (x : ℂ) = T a) ∧ Symmetric T ∧ Concise T ∧
      IsLeast (ordinaryBudgets T) 9215 ∧
      ∃ s : ℕ, IsLeast (symmetricBudgets T) s ∧ 9215 < s ∧ s ≤ 36860 := by
  have hd : Compress.dimension tensor = 9215 := dimension_of_witness exampleData coordinates
  obtain ⟨row,_,ht,hc,_,ho,hs⟩ := Compress.image counterexample.1 hd
  let T := Compress.select row tensor
  have equiv (r : ℕ) : r ∈ ordinaryBudgets T ↔ 9215 ≤ r :=
    (ordinary_iff T r).trans ((ho r).trans (exact_separation.1 r))
  have h₁ : IsLeast (ordinaryBudgets T) 9215 :=
    ⟨(equiv 9215).mpr le_rfl,fun i hi => (equiv i).mp hi⟩
  have h₂ : (36860 : ℕ) ∈ symmetricBudgets T :=
    (symmetric_iff T _).mpr ((hs _).mpr (polarize counterexample.1 counterexample.2.1))
  have hm : ∃ i, i ∈ symmetricBudgets T := ⟨_,h₂⟩
  have hmin : IsLeast (symmetricBudgets T) (Nat.find hm) :=
    ⟨Nat.find_spec hm,fun _ hv => Nat.find_min' hm hv⟩
  refine ⟨T,fun a => arithmetic_witness (row ∘ a),ht,hc,h₁,_,hmin,?_,hmin.2 h₂⟩
  exact lt_of_not_ge fun h =>
    counterexample.2.2 (((hs _).mp ((symmetric_iff T _).mp hmin.1)).mono h)

end TensorFrontiers.TR10
