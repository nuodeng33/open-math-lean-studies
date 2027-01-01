import LumenBudget

namespace KSLumen

open Module
noncomputable section
variable {B E V : Type} [AddCommGroup B] [Module ℚ B] [Fintype E]

theorem center_rank {b : E × Bool → B} (h : FreeSum b)
    (cent : V → B) (ends : E × Bool → V)
    (pair : ∀ i, b (i,false) + b (i,true) =
        cent (ends (i,false)) + cent (ends (i,true)))
    (C : Submodule ℚ B) [Module.Finite ℚ C] (hc : ∀ i, cent i ∈ C) :
    Fintype.card E ≤ 1 + finrank ℚ C := by
  let L : ℚ × C →ₗ[ℚ] ℚ × B := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap C.subtype
  let U := LinearMap.range L
  have hs : Submodule.span ℚ
      (Set.range (fun i => lift (b (i,false)) + lift (b (i,true)))) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(1+1, ⟨_, C.add_mem (hc (ends (i,false))) (hc (ends (i,true)))⟩),?_⟩
    exact Prod.ext rfl (pair i).symm
  have hd : finrank ℚ U ≤ 1 + finrank ℚ C := by
    simpa only [finrank_prod, finrank_self] using LinearMap.finrank_range_le L
  rw [← finrank_span_eq_card (rows h)]
  exact le_trans (Submodule.finrank_mono hs) hd

theorem no_centers {b : E × Bool → B} (h : FreeSum b)
    (many : Fintype.card E = 45)
    (cent : V → B) (ends : E × Bool → V)
    (pair : ∀ i, b (i,false) + b (i,true) =
        cent (ends (i,false)) + cent (ends (i,true)))
    (C : Submodule ℚ B) [Module.Finite ℚ C] (hc : ∀ i, cent i ∈ C)
    (small : finrank ℚ C ≤ 11) : False := by
  have := center_rank h cent ends pair C hc
  omega

end

end KSLumen