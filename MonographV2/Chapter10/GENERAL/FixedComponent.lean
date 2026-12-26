import RawCompiler
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section
set_option autoImplicit false

/-- Extract a strict feasible error in one prescribed component from (1),
without making an attainment assumption. -/
theorem component_strict_error {m : ℕ} {x : RawWeights m}
    (hx : x ∈ robustLocus (rawMap m))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn (robustLocus (rawMap m)) x)
        = E m δ.val)
    (a : Gap) {b : ℝ} (hb : E m a.val < b) :
    ∃ θ ∈ connectedComponentIn (robustLocus (rawMap m)) x,
      ∃ ε < b, Fits (rawPoly m θ) a.val ε := by
  let C := connectedComponentIn (robustLocus (rawMap m)) x
  have hne : (((fun θ => profile a (rawMap m θ)) '' C)).Nonempty :=
    ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩⟩
  have h : ∃ θ ∈ C, profile a (rawMap m θ) < b := by
    by_contra hn
    push Not at hn
    have hle : b ≤ sInf ((fun θ => profile a (rawMap m θ)) '' C) := by
      apply le_csInf hne
      rintro _ ⟨θ,hθ,rfl⟩
      exact hn θ hθ
    rw [hinf a] at hle
    exact (not_lt_of_ge hle) hb
  obtain ⟨θ,hθ,hθb⟩ := h
  refine ⟨θ,hθ,profile a (rawMap m θ),hθb,?_⟩
  rw [←rawMap_polyVec]
  exact (profile_Fits_iff a _ _).mpr le_rfl

/-- Band monotonicity works also for the vacuous band when δ>1;
the error margin and the weight are chosen before δ. -/
theorem component_strict_all_larger {m : ℕ} {x : RawWeights m}
    (hx : x ∈ robustLocus (rawMap m))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap m θ)) '' connectedComponentIn (robustLocus (rawMap m)) x)
        = E m δ.val)
    (a : Gap) {b : ℝ} (hb : E m a.val < b) :
    ∃ θ ∈ connectedComponentIn (robustLocus (rawMap m)) x,
      ∃ ε < b, ∀ δ : ℝ, a.val ≤ δ → Fits (rawPoly m θ) δ ε := by
  obtain ⟨θ,hθ,ε,hε,hfit⟩ := component_strict_error hx hinf a hb
  exact ⟨θ,hθ,ε,hε,fun δ hδ => ⟨hfit.1,fun t ht => hfit.2 t ⟨hδ.trans ht.1,ht.2⟩⟩⟩

end
end MF01.General
