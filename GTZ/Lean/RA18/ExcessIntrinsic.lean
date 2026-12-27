module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessGame
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The simultaneous minimum and the open-presentation theorem of StructureCompetition give a common positive price under retained presentations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


def Advantage (t : ℝ) (K : Set (Space ι r)) (j : ℕ) : Prop :=
  let f := output ι r t
  W_inf_M f K = 0 ∧ W_inf_R f K = 0 ∧ 0 < W_M f K j ∧ W_R f K j = W_M f K j ∧
    ∀ (Q : Type) [TopologicalSpace Q] (q : Q → Program ι r t),
      Continuous q → Function.Surjective q →
      (∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
        W_M f K j ≤ W_R (f ∘ q) K j ∧
        (IsOpenMap q → W_inf_R (f ∘ q) K = 0)) ∧
      (∀ [Nonempty (ConnectedComponents (stableCore (f ∘ q)))],
        W_M f K j ≤ W_M (f ∘ q) K j)


section

variable {Z X : Type} [TopologicalSpace Z] [PseudoMetricSpace X]

theorem transport (f : Z → X) {K : Set X} {j : ℕ}
    (hk : IsCompact K) (hne : K.Nonempty) (hj : 1 ≤ j)
    (he : stableCore f = robustLocus f) (hp : (stableCore f).Nonempty)
    (hm : W_inf_M f K = 0) (hl : 0 < W_M f K j) :
  W_inf_M f K = 0 ∧ W_inf_R f K = 0 ∧ 0 < W_M f K j ∧ W_R f K j = W_M f K j ∧
    ∀ (Q : Type) [TopologicalSpace Q] (q : Q → Z),
      Continuous q → Function.Surjective q →
      (∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
        W_M f K j ≤ W_R (f ∘ q) K j ∧
        (IsOpenMap q → W_inf_R (f ∘ q) K = 0)) ∧
      (∀ [Nonempty (ConnectedComponents (stableCore (f ∘ q)))],
        W_M f K j ≤ W_M (f ∘ q) K j) := by
  obtain ⟨p,hp⟩ := hp
  have hsa : Nonempty (ConnectedComponents (stableCore f)) := ⟨ConnectedComponents.mk ⟨p,hp⟩⟩
  have hra : Nonempty (ConnectedComponents (robustLocus f)) :=
    ⟨ConnectedComponents.mk ⟨p,he ▸ hp⟩⟩
  have hq : W_inf_R f K = 0 := by
    unfold W_inf_M W_inf globalClosure at hm
    unfold W_inf_R W_inf globalClosure
    rw [← Set.image_iUnion,iUnion_stableComponentSet,he] at hm
    rw [← Set.image_iUnion,iUnion_componentSet]
    exact hm
  refine ⟨hm,hq,hl,
    W_M_eq_W_R_of_stableCore_eq_robustLocus f he hk hne hj,?_⟩
  intro Q _ q hc hs
  obtain ⟨hR,hM,_⟩ := theorem1_simultaneous_minimum f
  constructor
  · intro _
    refine ⟨hR Q q hc hs hk hne _ hj,fun ho => ?_⟩
    exact (theorem2_errors f hc ho hs hk hne).2.1.trans hq
  · intro _
    exact hM Q q hc hs hk hne _ hj

end

variable {t : ℝ} {K : Set (Space ι r)} {j : ℕ}

theorem intrinsic (hb : below t ι r) (hk : IsCompact K) (hne : K.Nonempty)
    (hd : K ⊆ Domain ι r t) (hl : misses K j) (hj : 1 ≤ j) :
    Advantage t K j := by
  let f := output ι r t
  have he : stableCore f = robustLocus f := (exact_core hb).1
  have hn := hne
  obtain ⟨d,h⟩ := hn
  obtain ⟨p,hp,_⟩ := all_stable hb (hd h)
  exact transport f hk hne hj he ⟨p,hp⟩ (all_zero hb hk hne hd)
    (stable_lower hb hk hne hd hl hj)

end RA18.Weight.Excess
