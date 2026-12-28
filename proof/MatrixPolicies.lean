module
public import SemiPresentation
public import StructureCompetition.MatrixPolynomial.Main
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Filter Topology MatrixPolynomial
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
theorem flagship_actual_semialgebraic (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {r : ℝ} (hr : 0 < r) (ht : tauBall P r 0 le_rfl = P.tau) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 r
    W_inf_R (f ∘ q) K = 0 ∧ W_inf_M (f ∘ q) K = 0 ∧
    ∀ j, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
      0 < W_R (f ∘ q) K j ∧ 0 < W_M (f ∘ q) K j := by
  let f := matPoly (𝕜 := 𝕜) (n := n) P
  let K : Set (HermitianMat 𝕜 n) := Metric.closedBall 0 r
  let e := (toHermitianSubmodule (𝕜 := 𝕜) (n := n)).toHomeomorph
  obtain ⟨T, -, hcov⟩ := (exact_global_strategy_count (𝕜 := 𝕜) (n := n) P).1
  have h := retained_matrix_policy_transfer e f q (continuous_matPoly P) hq T
    ((subset_univ _).trans hcov) K
  obtain ⟨hz,hm,hn⟩ := flagship_presentation_minimality P hq.1 hq.2.1 hr ht
  have hz' : W_inf_target f K = 0 := by
    exact (W_inf_target_comp f hq.2.1 K).symm.trans hz
  let _ := h.2.2.1
  let _ := h.2.2.2
  exact ⟨h.1.trans hz',h.2.1.trans hz',fun j hj hb => ⟨(hm j hj).2 hb,(hn j hj).2 hb⟩⟩
end StructureCompetition.ChapterEight
