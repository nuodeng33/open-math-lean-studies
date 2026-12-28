module

public import StructureCompetition.Intrinsic.Smaller

/-! A single exponent controls all positive shells independently of the two radii. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable [Fintype ι] {J : Finset ι} {x : E} {R t : ℝ} {N k j m : ℕ}

lemma buffer_test (eq : active c x = J) :
    buffer c J x R N k t (t^j) ∩ c.domain ⊆ {v | gap v x < R} ∩ c.testSet (N*j+k) x := by
  rintro v ⟨⟨hv,hb⟩,hd⟩
  refine ⟨hv,hd,fun i hi => ?_⟩
  have mem : i ∈ J := eq ▸ active_mem.mpr hi
  obtain ⟨lt,le⟩ := hb i mem
  rw [pow_add,pow_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (c.nh i v) N) lt.le j) (pow_nonneg (c.nh i v) k)).trans le

variable [FiniteDimensional ℝ Y]

theorem Data.shell_step (D : Data c f L) (J : Finset ι) (B : ℕ)
    (hJ : J.card ≤ m+1) (old : Valid c f L k m) :
    ∃ K : ℕ, 0 < K ∧ ∀ x ∈ c.domain, active c x = J → ∀ (r R : ℝ),
      0 < r → r < R → far c J x R → ∀ᶠ t in 𝓝[>] (0:ℝ),
        shell c f L J x r R B t ⊆ f '' ({v | gap v x < R} ∩ c.testSet K x) := by
  obtain ⟨N,hN,hi⟩ := D.initial_step J B
  obtain ⟨j,hj,choose⟩ := PowerEstimate.uniform_choice (D.second J B N k)
  refine ⟨N*j+k,Nat.add_pos_left (Nat.mul_pos hN hj) _,fun x hx he r R hr le hf => ?_⟩
  have hn : (centerSet c f J x r).Nonempty := ⟨f x,center_self hx he hr.le⟩
  have hR : (centerSet c f J x R).Nonempty := ⟨f x,center_self hx he (hr.trans le).le⟩
  have inner : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      secondTest c f L J B N k ((x,r,R),t,a) := by
    filter_upwards [self_mem_nhdsWithin,hi x r R hf hn le] with t ht hp
    exact D.shell_cost hf hR hJ old ht hp
  filter_upwards [self_mem_nhdsWithin,choose (x,r,R) inner] with t ht hc y hy
  exact image_mono (buffer_test (R := R) (t := t) (N := N) (k := k) (j := j) he)
    (hc (t^j) ⟨pow_pos ht j,le_rfl⟩ y hy)

end Lift

end
end StructureCompetition.Intrinsic
