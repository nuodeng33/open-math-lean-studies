import RankCompetition.TR05.RowPacket
import RankCompetition.TR05.Grouped
import NLA.Proofs.TR06.AlgebraicLocusPolynomial

/-!
Necessary ordinary parameter count and sufficient certified collision
criterion. Both statements apply to the original tensor coordinates.
-/

set_option autoImplicit false
noncomputable section
open Module NLA.Statements.TR06 NLA.TR06.Segre NLA.Proofs.TR06.AlgebraicLocus
open RankCompetition.TR05.Pair
namespace RankCompetition.TR05

variable {d r D k : ℕ} {n : Fin d → ℕ} {m : Fin D → ℕ}

theorem ambient (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) :
    r * (1 + ∑ i, (n i - 1)) ≤ ∏ i, n i := by
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨w,_,h⟩ := Pair.Block.ordinary_point p (by omega)
    (fun i => by have := hn i;omega) hr hg
  let F := NLA.TR06.Segre.sum (𝕜:=ℝ) (anchors p r)
  let A := fderiv ℝ F w
  have hi : Function.Injective A := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    intro q
    let L (t : ℝ) := w + t • (x-y)
    have hl : HasDerivAt L (x-y) 0 := by
      simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const (x-y)).const_add w
    have hs : HasFDerivAt F A (L 0) := by
      rw [show L 0 = w by simp [L]]
      exact ((contDiff_segreSum _ 1).differentiable one_ne_zero w).hasFDerivAt
    have hv := hs.comp_hasDerivAt (0:ℝ) hl
    rw [map_sub,he,sub_self] at hv
    exact coordinate_deriv hv q
  have le := LinearMap.finrank_le_finrank_of_injective (f:=A.toLinearMap) hi
  rw [(dimension_statement d n r (anchors p r)).2.1] at le
  simpa only [NLA.TR06.expectedDimension,NLA.TR06.Tensor,NLA.TR06.TensorIndex,finrank_euclideanSpace,
    Fintype.card_pi,Fintype.card_fin] using le

theorem certified (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hw : Radix.Ranked m k) (f : Fin D ↪ Fin d)
    (he : ∀ i, m i ≤ n (f i)) (hk : r ≤ k + 2) : InfiniteMean n r := by
  obtain ⟨p,a,b,x,hab,hx,ht⟩ := Pair.Block.certified_test hd hn hr hk hw f he
  exact Pair.infinite_of_test hd hn hr hg hab hx ht

end RankCompetition.TR05
