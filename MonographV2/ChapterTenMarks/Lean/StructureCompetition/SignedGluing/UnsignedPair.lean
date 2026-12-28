module

public import StructureCompetition.SignedGluing.UnsignedComparison

/-!
# Two independently optimized unsigned tests off the exceptional set

FIVE-JOINT.md (3). The separation factor records explicitly what
happens at collapsing prescribed positions.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem unsigned_pair {S : Set TrialSpace} (hs : IsCompact S) (hd : ∀ x ∈ S, domain x) :
    ∃ K > (0:ℝ), ∀ (P : Prefix) (F G D E : ℝ[X]) (s t : ℝ),
      StandardPair F G → F ∈ P.V*P.V → G ∈ P.V*P.V → P.h ≠ 0 → residue P ≠ 0 →
      D-P.H ∈ early → E-P.H ∈ early → s ≠ t →
      packed (F+C s*G) D ∈ S → packed (F+C t*G) E ∈ S →
      rho24 F G ≤ K * max 1 |residue P|⁻¹ * (1+2*(1+|s|)/|t-s|) *
        max (rhoUnsigned (packed (F+C s*G) D)) (rhoUnsigned (packed (F+C t*G) E)) := by
  obtain ⟨K,hK,h⟩ := unsigned_comparison hs hd
  refine ⟨K,hK,?_⟩
  intro P F G D E s t hp hf hg hh hn hD hE ht ha hb
  have hc := (h _ ha P (test_at hp hf hg hh hD s) hn).2
  have hu := (h _ hb P (test_at hp hf hg hh hE t) hn).2
  have hm := max_le_max hc hu
  rw [← mul_max_of_nonneg _ _ (mul_nonneg hK.le (show 0 ≤ max 1 |residue P|⁻¹ from (factor_pos (residue P)).le))] at hm
  apply (joint_gamma P F G D E ht).trans
  rw [mul_comm (K*_),mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (zero_le_one.trans (separation_one s t))

end
end StructureCompetition.SignedGluing
