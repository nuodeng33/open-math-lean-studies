module

public import StructureCompetition.SignedGluing.TwoTests

/-!
# Signed five-product comparison for all six-gate competitors

SIGNED-GLUING.md (4). The constant is fixed on a compact set of
individual weak tests. The displayed separation factor retains its
full dependence on the prescribed positions.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem signed_pair {S : Set TrialSpace} (hs : IsCompact S)
    (hd : ∀ x ∈ S, domain x) :
    ∃ K > (0:ℝ), ∀ (P : Prefix) (F G D E : ℝ[X]) (s t : ℝ),
      StandardPair F G → F ∈ P.V*P.V → G ∈ P.V*P.V → P.h ≠ 0 →
      D-P.H ∈ early → E-P.H ∈ early → s ≠ t →
      packed (F+C s*G) D ∈ S → packed (F+C t*G) E ∈ S →
      rho24 F G ≤ K * (1+2*(1+|s|)/|t-s|) *
        rate (residue P) (epsilon (tests F G D E s t)) := by
  obtain ⟨K,hK,h⟩ := signed_gluing hs hd
  refine ⟨K,hK,?_⟩
  intro P F G D E s t hp hf hg hh hD hE hn ha hb
  have hm (i : Bool) : tests F G D E s t i ∈ S := by cases i; exact ha; exact hb
  have ht := (h P _ hm (tests_weak hp hf hg hh hD hE s t)
    (fun _ => True) (fun _ _ => trivial)).2
  apply (joint_common hn F G D E (R:=fun _ => True) (fun _ _ => trivial)).trans
  rw [mul_comm K,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (zero_le_one.trans (separation_one s t))

theorem signed_pair_zero {P : Prefix} {F G D E : ℝ[X]} {s t : ℝ}
    (hp : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) (hh : P.h ≠ 0)
    (hD : D-P.H ∈ early) (hE : E-P.H ∈ early) (hn : s ≠ t)
    (hz : epsilon (tests F G D E s t) = 0) : rho24 F G = 0 := by
  have hR : ∀ Q : Prefix, Q.h ≠ 0 → True := fun _ _ => trivial
  have hc := (common_zero (tests_weak hp hf hg hh hD hE s t)
    (R:=fun _ => True) hR).mpr hz
  have hu := joint_common hn F G D E (R:=fun _ => True) hR
  rw [hc,mul_zero] at hu
  exact le_antisymm hu Metric.infDist_nonneg

end
end StructureCompetition.SignedGluing
