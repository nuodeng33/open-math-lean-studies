module
public import CubicPolicies
public import StructureCompetition.CubicMenus.Exact
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Topology MatrixPolynomial CubicMenus OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
universe u
theorem identity_retains_coordinates {E P : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : P ≃ₜ E) :
    SemiGeometry.Presents e (id : P → P) := by
  apply SemiGeometry.presents_of_graph continuous_id Function.surjective_id e.isEmbedding
  have h := SemiGeometry.semi_eq
    (RealProjection.PMap.fst : RealProjection.PMap (fun z : E × E => z.1))
    (RealProjection.PMap.snd : RealProjection.PMap (fun z : E × E => z.2))
  apply h.congr
  rintro ⟨y,x⟩
  constructor
  · intro hxy
    change y = x at hxy
    obtain ⟨p,rfl⟩ := e.surjective x
    exact ⟨p,Prod.ext hxy.symm rfl⟩
  · rintro ⟨p,hp⟩
    exact (Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp).2

/-- Original CUBIC-MENUS §1: strict *actual* one-policy advantage for all retained
semialgebraic presentations is equivalent to the stated strict numerical cut count.
Equality is on the no-advantage side, witnessed in the identity presentation. -/
theorem cubic_all_actual_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} {t a : ℝ}
    (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n),
      SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q →
      W_inf_R (cubic ht a ∘ q) K < W_R (cubic ht a ∘ q) K 1 ∧
      W_inf_M (cubic ht a ∘ q) K < W_M (cubic ht a ∘ q) K 1) ↔
      n < 2 * outlierCap n (2*a^3) t := by
  have hne := test_nonempty ht hn hSK
  have hid := identity_retains_coordinates (toHermitianSubmodule (𝕜 := 𝕜) (n := n)).toHomeomorph
  obtain ⟨h0,-,h1⟩ := cubic_menus ht ha hK hne
  have hcrit := cubic_strict_advantage ht ha hn hK hSK hKB
  constructor
  · intro hall
    have ha' := (hall _ id hid).1
    change W_inf_R (cubic ht a) K < W_R (cubic ht a) K 1 at ha'
    exact hcrit.mp (h0 ▸ ha')
  · intro h Q _ q hq
    obtain ⟨hz,hz',hR,hM⟩ := cubic_actual_presentation ht ha q hq hK hne (j := 1) le_rfl
    have hp := hcrit.mpr h
    rw [(h1 1 le_rfl).1] at hp
    exact ⟨hz ▸ hp.trans_le hR,hz' ▸ hp.trans_le hM⟩
end StructureCompetition.ChapterEight
