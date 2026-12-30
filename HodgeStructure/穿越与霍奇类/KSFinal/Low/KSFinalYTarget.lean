import KSFinalYPeriod

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))



theorem free_after (W : Set (Four N)) (P : Op N) (hp : P∈free C hc H) (M : Op N)
    (hm : M∈linearDepth C hc H W) : P*M∈linearDepth C hc H W := by
  induction hm using Submodule.span_induction with
  | mem A hA =>
    rcases hA with h|⟨p,hw,B,hB,D,hD,rfl⟩
    · exact no_cost C hc H W ((free C hc H).mul_mem hp h)
    rw [← mul_assoc]
    exact Submodule.subset_span
      (Or.inr ⟨p,hw,P*B,(free C hc H).mul_mem hp hB,D,hD,rfl⟩)
  | zero => rw [mul_zero];exact (linearDepth C hc H W).zero_mem
  | add A D _ _ ha hd =>
    rw [mul_add]
    exact (linearDepth C hc H W).add_mem ha hd
  | smul t A _ ha =>
    rw [mul_smul_comm]
    exact (linearDepth C hc H W).smul_mem _ ha

open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
    (F : FamilyData K d)

open KSClifford.System


def depth (W : Set Packet) := linearDepth Actual.χ Actual.skew (joint F) W

theorem known (W : Set Packet) {A : Actual.O} (h : A∈F.maps) : A∈depth F W :=
  no_cost _ _ _ _ h

theorem target_from_read (hd : d≠0) (W : Set Packet)
    (h : Quartic.read observedQ∈depth F W) : wanted d∈depth F W := by
  obtain ⟨U,hU,V,hV,he⟩ := F.one_use hd
  rw [he]
  have hU' : U∈ free Actual.χ Actual.skew (joint F) := by rw [Criterion.maps_eq]; exact hU
  have ht := (depth F W).add_mem h (known F W hV)
  exact free_after Actual.χ Actual.skew (joint F) W U hU' (Quartic.read observedQ + V) ht

/-- Exact one-layer criterion for the eight-axis projection in every
    nonempty family, including all special endomorphisms. -/
theorem projector [Nonempty I] (hd : d≠0) (W : Set Packet) (h : ∀ p∈W, passes F p) :
    wanted d∈depth F W ↔ observedQ∈(F.products ⊔ orbit (joint F) W) := by
  constructor
  · intro hm
    have ht : (system hd).proj (tr ℚ KSFull.C)∈depth F W := by
      rw [← line_restore _ 0,target hd]
      exact (depth F W).add_mem hm (known F W (marker_free F hd))
    have hh := one_necessary _ _ _ W (joint_invariant F) (fun _ hp => (h _ hp).1)
      (fun _ hp => horizontal_actual F _ (h _ hp).1 (h _ hp).2) ht
    rw [read_projector hd,tier,Criterion.products_eq F] at hh
    have he := (F.products ⊔ orbit (joint F) W).smul_mem (96:ℚ) hh
    rwa [smul_inv_smul₀ (by norm_num : (96:ℚ)≠0)] at he
  intro hn
  exact target_from_read F hd W ((actual_layer F W h _ observed_alt).mpr hn)

end Layer
end
end KSFinal
