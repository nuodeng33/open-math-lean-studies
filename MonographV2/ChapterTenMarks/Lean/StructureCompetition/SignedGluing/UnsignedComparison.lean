module

public import StructureCompetition.SignedGluing.FixedBound

/-!
# Uniform comparison with the fixed-prefix product distance

FIVE-JOINT.md (1). The sole extra condition is nonzero η. The two
five-gate readout caps are imposed only on the outputs and the cost
on the right uses the unrestricted unsigned test.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem unsigned_comparison {S : Set TrialSpace} (hs : IsCompact S)
    (hd : ∀ x ∈ S, domain x) :
    ∃ K > (0:ℝ), ∀ x ∈ S, ∀ P, TestPoint P x → residue P ≠ 0 →
      rhoUnsigned x ≤ gammaDist P x ∧
      gammaDist P x ≤ K*max 1 |residue P|⁻¹ * rhoUnsigned x := by
  obtain ⟨K,δ,h⟩ := small_rule hs hd
  obtain ⟨M,hm,hM⟩ := gamma_bounded hs hd
  let C := fixedMultiplier K M δ
  have hp : 0 < C := lt_max_of_lt_left (zero_lt_one.trans_le h.one)
  refine ⟨C,hp,?_⟩
  intro x hx P hP hn
  refine ⟨hP.lower,?_⟩
  rw [mul_assoc]
  have he : Tendsto (fun e => C*(lossFactor (residue P)*e)) (𝓝[>] (rhoUnsigned x))
      (𝓝 (C*(lossFactor (residue P)*rhoUnsigned x))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _).const_mul _
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with e he'
  exact h.fixed hm (hM x hx P hP) hx hP hn he'

theorem gamma_approx {P : Prefix} {x : TrialSpace} {e : ℝ} (h : gammaDist P x < e) :
    ∃ p, MarkValue P p ∧ dist x.1 (coefficients p) < e := by
  obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := (Metric.infDist_lt_iff (gamma_nonempty P)).mp h
  exact ⟨p,hp,he⟩

theorem joint_gamma (P : Prefix) (f g d e : ℝ[X]) {s t : ℝ} (hn : s ≠ t) :
    rho24 f g ≤ separationFactor s t * max (gammaDist P (packed (f+C s*g) d))
      (gammaDist P (packed (f+C t*g) e)) := by
  have hs := zero_lt_one.trans_le (separation_one s t)
  rw [mul_comm,← div_le_iff₀ hs]
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨u,hu,h₁⟩ := gamma_approx (max_lt_iff.mp hr).1
  obtain ⟨v,hv,h₂⟩ := gamma_approx (max_lt_iff.mp hr).2
  rw [div_le_iff₀ hs,mul_comm]
  exact ((recover_joint hn hu hv).bounds f g).trans (recovered_dist hn h₁.le h₂.le)

end
end StructureCompetition.SignedGluing
