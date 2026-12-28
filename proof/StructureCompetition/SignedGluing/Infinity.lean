module

public import StructureCompetition.SignedGluing.ReverseSecond

/-!
# Uniform exclusion of the pure twenty and all escaping positions

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. The reversed divided
difference is nonzero at zero. This excludes active positions all the
way out to infinity, for arbitrary moving frames.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def TwoOrLow (z : Panel) :=
  testB z.1 z.2.2.2 = 0 ∧
    ((∃ s t, s ≠ t ∧ HasSquare z s ∧ HasSquare z t) ∨ fifth z = 0)

theorem decoded.two_or_low {L : Retract} {x : TrialSpace} (h : decoded L x) :
    TwoOrLow (readPanel L x) := by
  refine ⟨testB_square (pairBase x) (readQuad (secondFrame L x).1),?_⟩
  rcases h.2.2.2 with ⟨s,t,hn,_,hs,ht⟩|⟨_,hg⟩
  · exact Or.inl ⟨s,t,hn,h.mark hs,h.mark ht⟩
  rw [h.2.2.1] at hg
  exact Or.inr (pure_fifth h.1 hg)

theorem reversed_zero (z : Panel) : reversedB z 0 = fifth z := by
  simp [reversedB,reverseRows,fifth]

theorem continuous_reversed : Continuous (fun q : Panel × ℝ => reversedB q.1 q.2) := by
  unfold reversedB slopeB triB reverseRows
  fun_prop

variable {z w : Panel}

theorem HasSquare.reversed {t : ℝ} (h : HasSquare z t) (ht : t ≠ 0)
    (ha : TwoOrLow z) : reversedB z t⁻¹ = 0 := by
  have he := reversedB_identity z t⁻¹
  rw [reverse_arc z ht,(cubic_scale ..).2,h.passes.2,ha.1,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero ht)

theorem exclude_infinity (hz : fifth z ≠ 0) :
    ∃ R : ℝ, ∀ᶠ w in 𝓝 z, TwoOrLow w →
      (∃ s t, s ≠ t ∧ HasSquare w s ∧ HasSquare w t) ∧
      ∀ t, HasSquare w t → |t| ≤ R := by
  have hn : reversedB z 0 ≠ 0 := by rwa [reversed_zero]
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
    (continuous_reversed.continuousAt (x:=(z,0)).eventually_ne hn)
  refine ⟨r⁻¹,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  intro h
  have h₁ (u : ℝ) (hu : |u| < r) : reversedB w u ≠ 0 := by
    apply hh (a:=(w,u))
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hw (by rwa [dist_zero_right,Real.norm_eq_abs])
  have hf := h₁ 0 (by rwa [abs_zero])
  rw [reversed_zero] at hf
  refine ⟨h.2.resolve_right hf,?_⟩
  intro t ht
  by_contra! hg
  have hp := (inv_pos.mpr hr).trans hg
  have hk : |t⁻¹| < r := by rw [abs_inv]; exact inv_lt_of_inv_lt₀ hr hg
  exact h₁ _ hk (ht.reversed (abs_pos.mp hp) h)

end
end StructureCompetition.SignedGluing
