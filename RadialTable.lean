module

public import AtomicLaw
public import HallTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}


namespace Table
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure ι} [IsFiniteMeasure ν]
  {X : ι → E} {V : Dict E m}

theorem radial_table (hl : 0 < lam) (hc : ∀ i, lam < ‖X i‖ →
      ∃ j, (V j:E) = direction (X i)) (hu : Optimal lam (ν.map X) U) :
    ∀ i, 0 < ν.real {i} → lam < ‖X i‖ → ∃ j, (U j:E) = direction (X i) := by
  have hh := hu V
  rw [discrete_objective _ _ hl,discrete_objective _ _ hl] at hh
  have hs (i : ι) (_ : i ∈ Finset.univ) :
      ν.real {i} * loss lam (X i) V ≤ ν.real {i} * loss lam (X i) U :=
    mul_le_mul_of_nonneg_left (((radial_iff hl).mpr (hc i)).trans_le (radial_bound hl))
      measureReal_nonneg
  have he := (Finset.sum_eq_sum_iff_of_le hs).mp (le_antisymm (Finset.sum_le_sum hs) hh)
  intro i hi
  exact (radial_iff hl).mp ((mul_left_cancel₀ hi.ne' (he i (Finset.mem_univ i))).symm.trans
    ((radial_iff hl).mpr (hc i)))

theorem exact_recovery (hl : 0 < lam) (hi : Function.Injective V)
    (hc : ∀ i, lam < ‖X i‖ → ∃ j, (V j:E) = direction (X i))
    (hs : ∀ j, ∃ i, 0 < ν.real {i} ∧ lam < ‖X i‖ ∧ (V j:E) = direction (X i))
    (hu : Optimal lam (ν.map X) U) :
    ∃ τ : Equiv.Perm (Fin m), ∀ j, U (τ j) = V j := by
  have h (j : Fin m) : ∃ k, U k = V j := by
    obtain ⟨i,hp,hh,he⟩ := hs j
    obtain ⟨k,hk⟩ := radial_table hl hc hu i hp hh
    exact ⟨k,Subtype.ext (hk.trans he.symm)⟩
  choose f hf using h
  have hfi : Function.Injective f := fun i j hij =>
    hi ((hf i).symm.trans ((congrArg U hij).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi),hf⟩

theorem zero_error (τ : Equiv.Perm (Fin m)) (hh : ∀ j, U (τ j) = V j) :
    Recovers V U 0 := by
  refine ⟨τ,fun j => ?_⟩
  rw [hh,real_inner_self_eq_norm_sq,unit_norm,one_pow,sub_zero]

#print axioms exact_recovery
end Table
end Dictionary
