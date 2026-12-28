module

public import StructureCompetition.SignedGluing.Weight

/-!
# The scalar bound for every small testing tolerance

SIGNED-GLUING.md §4. Charge the input perturbation, the restored
pair, the transported terminal old readout and any lost leading row to
one product estimate.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {d : Witness} {S : Set TrialSpace} {K δ M e : ℝ}

theorem LiftBound.output_norm (b : LiftBound d.code K M) : ‖coefficients d.output‖ ≤ M := by
  have h := b.size
  rw [show d.code.1 = d.family from rfl,d.initial_lift] at h
  exact h

theorem Witness.small_tolerance (h : SmallRule S K δ) (hx : ∀ i, d.family i ∈ S)
    (b : LiftBound d.code K M) (he : epsilon d.family < e) (hr : e < δ) :
    markedCost (coefficients d.output) ≤ M*M*K*K * rate (residue d.P) e := by
  obtain ⟨σ,hs,_,y,hy,hd⟩ := h.glue hx d.test he hr
  have hk := zero_le_one.trans h.one
  have hm := zero_le_one.trans b.one
  have hp := (epsilon_nonneg _).trans_lt he
  have h₁ := hr.le.trans h.short
  have h₂ : rate (residue d.P) e ≤ 1 :=
    (rate_le_sqrt _ hp.le).trans (by simpa using Real.sqrt_le_sqrt h₁)
  have ht := b.variation _ y (hs.trans (mul_le_of_le_one_right hk h₁))
    (hd.trans (mul_le_of_le_one_right hk h₂))
  change dist (scalarLift (d.code,0,d.family)) _ ≤ M * max _ (dist d.family y) at ht
  rw [d.initial_lift] at ht
  have h₃ := rate_covers _ hp.le (scale_bound h.one (h.eta _ (hx false) d.P (d.test false)) h₁)
  have h₄ := max_le (hs.trans (mul_le_mul_of_nonneg_left h₃ hk))
    (hd.trans (le_mul_of_one_le_left (mul_nonneg hk (rate_nonneg _ hp.le)) h.one))
  have hl := lift_error b.one b.output_norm (d.genuine_lift hy)
  exact hl.trans ((mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left h₄ hm)) hm
    ).trans_eq (by ring))

theorem Witness.small_loss (h : SmallRule S K δ) (hx : ∀ i, d.family i ∈ S)
    (b : LiftBound d.code K M) (he : epsilon d.family < δ) :
    markedCost (coefficients d.output) ≤ M*M*K*K * d.loss := by
  apply ge_of_tendsto ((rate_tendsto (residue d.P) (epsilon_nonneg d.family)).const_mul (M*M*K*K))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with r hl hr
  exact Witness.small_tolerance h hx b hl hr

end
end StructureCompetition.SignedGluing
