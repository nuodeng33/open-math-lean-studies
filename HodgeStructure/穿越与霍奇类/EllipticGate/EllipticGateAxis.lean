import EllipticGateSharp

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {H : Type} [AddCommGroup H] [Module ℂ H]
  (s : System ℂ H I) (π : H →ₗ[ℂ] Block I F)


def row_match : Prop :=
  ∀ i x, x ∈ (reading s i).map π ↔ ∀ j, j ≠ i → x j = 0

theorem missing_zero (hg : row_match s π) (i : I) : menus s π i ⊆ off i := by
  let ev : Block I F →ₗ[ℂ] F := PiLp.projₗ 2 _ i
  have h : joint s (except i) ≤ LinearMap.ker (ev.comp π) := by
    refine iSup₂_le fun j hj x hx => ?_
    exact (hg j _).mp ⟨x,hx,rfl⟩ i (Ne.symm hj)
  rintro _ ⟨a,ha,rfl⟩
  exact h ha

omit [NormedSpace ℂ F] in
theorem shatter [DecidableEq I] (x : Block I F) :
    ∑ i : I, (PiLp.single 2 i (x i) : Block I F) = x := by
  ext j
  simp

end EllipticGate
