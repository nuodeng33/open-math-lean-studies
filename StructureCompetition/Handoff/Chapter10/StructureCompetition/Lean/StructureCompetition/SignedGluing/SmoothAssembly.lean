module

public import StructureCompetition.SignedGluing.SmoothSquare

/-!
# Full coefficient recovery and the linear frame

FIVE-JOINT.md §2 and SIGNED-GLUING.md §2. Use the full coefficient
norm on both outputs. The leading term and the old readout are included.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {P : E → Prefix}

theorem SmoothPrefix.frame_smooth (h : SmoothPrefix x P) {v : E → Coords}
    (hv : ContDiffAt ℝ 1 v x) : ContDiffAt ℝ 1 (fun y => frameMap (P y) (v y)) x :=
  (((h.top.mul (h.operand hv.fst)).add (h.rows hv.snd.fst)).add (h.old hv.snd.snd)).vector

theorem SmoothPrefix.assembly_smooth (h : SmoothPrefix x P) {v : E → Coords}
    {r : E → Six} (hv : ContDiffAt ℝ 1 v x) (hr : ContDiffAt ℝ 1 r x) :
    ContDiffAt ℝ 1 (fun y => coefficients (assembleSquare (P y) (v y) (r y))) x := by
  have hm := h.rows (h.restore hv.fst hr)
  have hw := h.old hv.snd.snd
  exact (((h.top.square.add (h.top.mul (h.operand hv.fst))).add hm).add hw).vector

abbrev Input := TrialSpace × ℝ × Coords × Six

def shiftedLow (x : TrialSpace) (t : ℝ) := trialLow x + C t*X^3

def restorePoint (z : Input) : TrialSpace :=
  packed (assembleSquare (vary (base z.1) z.2.1) z.2.2.1 z.2.2.2) (shiftedLow z.1 z.2.1)

def normalized (x : TrialSpace) := packed (trialTop x) (trialLow x)

def remainder (x : TrialSpace) := coefficients (trialTop x) - coefficients ((base x).T^2)

variable {y : TrialSpace}

theorem window.normal_smooth (h : window y) : ContDiffAt ℝ 1 normalized y :=
  h.top_rule.coefficients.prodMk h.low_rule.coefficients

theorem window.remainder_smooth (h : window y) : ContDiffAt ℝ 1 remainder y :=
  h.top_rule.coefficients.sub h.smooth.top.square.vector

theorem restore_smooth {z : Input} (h : window z.1) : ContDiffAt ℝ 1 restorePoint z := by
  have hi : ContDiffAt ℝ 1 (fun t : Input => t) z := contDiffAt_id
  have hp := (h.smooth.comp hi.fst).move hi.snd.fst
  have hl : SmoothRows z (fun t : Input => trialLow t.1) :=
    fun i => (h.low_rule i).smooth.comp _ hi.fst
  have hm := hl.add ((const_rows z (X^3)).scale hi.snd.fst)
  exact (hp.assembly_smooth hi.snd.snd.fst hi.snd.snd.snd).prodMk hm.vector

end
end StructureCompetition.SignedGluing
