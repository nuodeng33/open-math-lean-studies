module

public import StructureCompetition.SignedGluing.SmoothLift

/-!
# The full scalar lift, including its degree-twenty pivot

SIGNED-GLUING.md §4. The output before translation and scaling is
coupled to one scalar row which detects loss of degree at the high
factor. This calculation uses no estimate on the size of a gate input.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev LiftArgs := Code × ℝ × TestPair

def liftOld (x : Code) (d : ℝ) :=
  oldValue (vary (base (x.1 false)) d) (oldVector (unpack x.2.1))

def liftF (x : Code) (y : TestPair) :=
  recoverF x.2.2.1 x.2.2.2 (upper (y false)) (upper (y true))

def liftG (x : Code) (y : TestPair) :=
  recoverG x.2.2.1 x.2.2.2 (upper (y false)) (upper (y true))

def scalarLift (z : LiftArgs) :=
  (coefficients (liftF z.1 z.2.2*liftG z.1 z.2.2+liftOld z.1 z.2.1),
    (liftG z.1 z.2.2).coeff 20)

set_option maxRecDepth 3072 in
theorem scalar_smooth {z : LiftArgs} (h : ready z.1) : ContDiffAt ℝ 1 scalarLift z := by
  have hz : ContDiffAt ℝ 1 (fun t : LiftArgs => t) z := contDiffAt_id
  have hy (i : Bool) : ContDiffAt ℝ 1 (fun y : LiftArgs => y.2.2 i) z :=
    contDiffAt_pi.mp hz.snd.snd i
  have hb : ContDiffAt ℝ 1 (fun y : LiftArgs => y.1.1 false) z :=
    contDiffAt_pi.mp hz.fst.fst false
  have hp := ((h.1 false).smooth.comp (f:=fun y : LiftArgs => y.1.1 false) (y:=z) hb).move hz.snd.fst
  have hw := hp.old (smooth_unpack hz.fst.snd.fst).read_old
  obtain ⟨hf,hg⟩ := smooth_interpolation hz.fst.snd.snd.fst hz.fst.snd.snd.snd h.2
    (smooth_unpack (hy false).fst) (smooth_unpack (hy true).fst)
  exact (((hf.mul hg).add hw).vector).prodMk (hg 20)

theorem Witness.old_zero (d : Witness) : liftOld d.code 0 = d.w := by
  have hd := (bounded_V d.P _ d.old).trans (by decide : 12 ≤ 64)
  change oldValue (vary (base (d.family false)) 0) (oldVector (unpack (coefficients d.w))) = _
  rw [unpack_coefficients hd,(d.test false).recover,vary_zero,old_vector_eq d.old]

theorem Witness.old_moved (d : Witness) (a : ℝ) :
    liftOld d.code a ∈ (vary d.P a).V := by
  unfold liftOld
  rw [show base (d.code.1 false) = d.P from (d.test false).recover]
  exact old_value_mem _ _

end
end StructureCompetition.SignedGluing
