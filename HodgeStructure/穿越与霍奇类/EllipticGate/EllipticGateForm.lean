import EllipticGateAxis

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {H : Type} [AddCommGroup H] [Module ℂ H]
  (s : System ℂ H I) (π : H →ₗ[ℂ] Block I F)


theorem realized (hg : row_match s π) (i : I) : off i ⊆ menus s π i := by
  classical
  intro x hx
  change x i = 0 at hx
  change x ∈ output s π (except i)
  rw [← shatter x]
  apply Submodule.sum_mem
  intro j _
  by_cases h : j = i
  · subst j
    rw [hx,(PiLp.single_eq_zero_iff _ _).mpr rfl]
    exact Submodule.zero_mem _
  · have h1 : (reading s j).map π ≤ output s π (except i) :=
      Submodule.map_mono (part s h)
    exact h1 ((hg j _).mpr fun l hl => PiLp.single_eq_of_ne _ hl _)

theorem equal_menus (hg : row_match s π) :
    menus s π = off := by
  ext i
  exact Set.ext_iff.mp (Subset.antisymm (missing_zero s π hg i) (realized s π hg i)) _

omit [Fintype I] in
theorem survives (hg : row_match s π) (u : F) (hu : ‖u‖ = 1)
    (i : I) : ∃ x ∈ reading s i, π x ≠ 0 := by
  classical
  have ht : PiLp.single 2 i u ∈ (reading s i).map π :=
    (hg i _).mpr fun j hj => PiLp.single_eq_of_ne _ hj _
  obtain ⟨x,hx,e⟩ := ht
  exact ⟨x,hx,by rw [e]; simp [show u ≠ 0 by intro hz; simp [hz] at hu]⟩

end EllipticGate
