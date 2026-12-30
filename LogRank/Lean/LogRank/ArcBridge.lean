module

public import LogRank.ArcBridgeCost
public import LogRank.ArcBridgeArray

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ}

theorem bridge_bound (r : ℝ) (H : Op Z d) (f : Coef Z d) (s h n : ℕ)
    {G J : Op Z d} {u u' : ℝ} (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    four d (fun p : Tape (Key Z d) h × Tape (Key Z d) n =>
      poly (liftT r H (cuts (bridgeStep G J)
        (cuts (stem Z d * patch G J u) f h p.1) n p.2) s)) ≤
      (max 1 (u/u'))^(4*h) * (16/u')^(4*n) *
        four d (strokes r (stem Z d * patch G J u') H f s (h+2*n)) := by
  have hv := div_nonneg (zero_le_one.trans hu) (zero_le_one.trans hu')
  exact array_bridge_four r H f s h n
    (bridge_first hu' hG gG hJ gJ hg) (patch_rate_cost hv hG gG hJ gJ hg)
    (bridge_second hu' hG gG hJ gJ hg) (bridge_weight_cost hu' hG gG hJ gJ hg)

theorem bridge_taylor (r : ℝ) (f : Coef Z d) (k h n : ℕ)
    {G J : Op Z d} {u u' : ℝ} (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    four d (fun p : Tape (Key Z d) h × Tape (Key Z d) n =>
      poly (liftT r (bent (bridgeMix J)*G) (cuts (bridgeStep G J)
        (cuts (stem Z d * patch G J u) f h p.1) n p.2) ((k-h)-2*n))) ≤
      (max 1 (u/u'))^(4*h) * (16/u')^(4*n) *
        four d (strokes r (stem Z d * patch G J u') (bent (bridgeMix J)*G)
          f (k-(h+2*n)) (h+2*n)) := by
  rw [Nat.sub_sub]
  exact bridge_bound r (bent (bridgeMix J)*G) f (k-(h+2*n)) h n hu hu' hG gG hJ gJ hg

end LogRank.Square.Fast.Arc
