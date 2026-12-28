module

public import StructureCompetition.Intrinsic.UniformPolynomial

/-! Off the specialized zero sets all signs, hence every prescribed predicate, are locally constant. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection SemiGeometry
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fiber_signs (S : Finset (PolyRing (E × Chain n))) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, ∀ᶠ z in 𝓝 (0 : Chain (n+1)),
      Rapid N z → ∀ᶠ y in 𝓝 (drop z), Agrees S (point (p,drop z)) (point (p,y)) := by
  classical
  choose A _ hA using fun q : PolyRing (E × Chain n) => uniform_polynomial q.val q.property
  let N := S.sup A + 1
  refine ⟨N,Nat.succ_pos _,fun p => ?_⟩
  have all : ∀ᶠ z in 𝓝 (0 : Chain (n+1)), ∀ q ∈ S,
      Rapid N z → ∀ᶠ y in 𝓝 (drop z), SameSign (q.val (p,drop z)) (q.val (p,y)) := by
    rw [Finset.eventually_all]
    intro q hq
    rcases hA q p with hv|hl
    · exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => by
        rw [hv,hv]
    have le : A q ≤ N := (Finset.le_sup (f := A) hq).trans (Nat.le_succ _)
    filter_upwards [hl.mono le] with z hz he
    have hp := (pow_pos he.bounds.1 N).trans_le (hz he)
    exact sign_near ((poly_continuous q.property).comp (continuous_const.prodMk continuous_id))
      (abs_pos.mp hp)
  filter_upwards [all] with z hz he
  unfold Agrees
  rw [Finset.eventually_all]
  exact fun q hq => hz q hq he

variable {P : E × Chain n → Prop}

theorem regular_near_zero (h : Semi P) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : E, ∀ᶠ z in 𝓝 (0 : Chain (n+1)),
      Rapid N z → ∀ᶠ y in 𝓝 (drop z), P (p,drop z) ↔ P (p,y) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨N,hN,e⟩ := fiber_signs S
  refine ⟨N,hN,fun p => ?_⟩
  filter_upwards [e p] with z hz he
  exact (hz he).mono fun y hy => hS _ _ hy

end PowerEstimate

end
end StructureCompetition.Intrinsic
