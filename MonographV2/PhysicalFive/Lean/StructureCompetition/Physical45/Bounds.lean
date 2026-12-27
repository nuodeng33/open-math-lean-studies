module

public import StructureCompetition.Physical45.Limit

/-! NIL-PHYSICAL-44. The scaled low coefficients and the inverse normalizations stay bounded on a full neighborhood. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps Topology Filter Set
open scoped Polynomial
noncomputable section

namespace Center
variable (y : Center) {P : Ambient} {r : ℝ}

def rows (P : Ambient) (r : ℝ) : Ambient := fun j => y.weight P r j.val

def factors (z : Data) := (y.rows z.1 z.2, lead z.1 z.2, (lead z.1 z.2)⁻¹,
    z.2*shift z.1 z.2,y.scale z.1 z.2)

lemma continuous_factors (hp : y.direction P 9 ≠ 0) :
    ContinuousAt y.factors (P,0) := by
  have hu : ContinuousAt (fun z : Data => y.rows z.1 z.2) (P,0) :=
    continuousAt_pi.mpr (fun j => y.weight_continuous hp j.val)
  have hl := lead_continuous.continuousAt (x := (P,0))
  exact hu.prodMk (hl.prodMk ((hl.inv₀ (by simp [lead])).prodMk
    ((continuousAt_snd.mul (shift_continuous P)).prodMk y.scale_continuous.continuousAt)))

structure Good (P : Ambient) (r B : ℝ) : Prop where
  regular : y.direction P 9 ≠ 0
  leading : lead P r ≠ 0
  cap : ‖y.factors (P,r)‖ < B

lemma good_near (hp : y.direction P 9 ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z : Data in 𝓝 (P,0), y.Good z.1 z.2 B := by
  let B := ‖y.factors (P,0)‖+1
  have h₁ : ContinuousAt (fun z : Data => y.direction z.1 9) (P,0) :=
    (continuous_apply 9).continuousAt.comp (y.direction_continuous.continuousAt.comp continuousAt_fst)
  have h₂ := lead_continuous.continuousAt (x := (P,0))
  have h₃ := (y.continuous_factors hp).norm
  refine ⟨B,by unfold B;positivity,?_⟩
  filter_upwards [h₁.eventually_ne hp,h₂.eventually_ne (by simp [lead] : lead P 0 ≠ 0),
    h₃.eventually (gt_mem_nhds (show ‖y.factors (P,0)‖ < B by unfold B;linarith))]
    with z a b c
  exact ⟨a,b,c⟩

lemma undo (P : Ambient) (r : ℝ) (hl : lead P r ≠ 0) :
    lead P r • taylor (-(r*shift P r)) (y.normalize P r) = y.raw P r := by
  rw [normalize,map_smul,taylor_taylor,neg_add_cancel,taylor_zero,smul_inv_smul₀ hl]

end Center

end
end StructureCompetition.Physical45
