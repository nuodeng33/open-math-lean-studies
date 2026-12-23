module

public import StructureCompetition.Intrinsic.StableSigns
public import StructureCompetition.Intrinsic.FirstBound

/-! A uniform gap between rapid positive chains and semialgebraic fibers of empty interior. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : E × Chain (n+1) → Prop}

theorem regular_chains (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, ∃ δ > (0:ℝ), ∀ x : Chain (n+1),
      x 0 < δ → Rapid N x → ∀ᶠ y in 𝓝 x, P (p,x) ↔ P (p,y) := by
  obtain ⟨N,hN,hn⟩ := regular_near_zero h
  exact ⟨N,hN,fun p => remove_first hN (hn p)⟩

theorem empty_interior (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, interior {x | P (p,x)} = ∅ →
      ∃ δ > (0:ℝ), ∀ x : Chain (n+1), x 0 < δ → Rapid N x → ¬P (p,x) := by
  obtain ⟨N,hN,hn⟩ := regular_chains h
  refine ⟨N,hN,fun p hp => ?_⟩
  obtain ⟨δ,hδ,he⟩ := hn p
  refine ⟨δ,hδ,fun x hx hr hv => ?_⟩
  have inInt : x ∈ interior {y | P (p,y)} :=
    mem_interior_iff_mem_nhds.mpr ((he x hx hr).mono fun y hy => hy.mp hv)
  rw [hp] at inInt
  exact inInt

theorem gap (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, interior {x | P (p,x)} = ∅ →
      ∃ δ > (0:ℝ), ∀ x : Chain (n+1), x 0 < δ → (∀ i, 0 < x i) →
        P (p,x) → ∃ i : Fin n, x i.castSucc ^ N < x i.succ := by
  obtain ⟨N,hN,hn⟩ := empty_interior h
  refine ⟨N,hN,fun p hp => ?_⟩
  obtain ⟨δ,hδ,he⟩ := hn p hp
  refine ⟨min δ 1,lt_min hδ one_pos,fun x hx hpos hP => ?_⟩
  by_contra! no
  have hh : ∀ i, x i ≤ 1 := by
    intro i
    induction i using Fin.induction with
    | zero => exact (lt_min_iff.mp hx).2.le
    | succ i ih => exact (no i).trans (pow_le_one₀ (hpos _).le ih)
  exact he x (lt_min_iff.mp hx).1 ⟨fun i => ⟨hpos i,hh i⟩,no⟩ hP

end PowerEstimate

end
end StructureCompetition.Intrinsic
