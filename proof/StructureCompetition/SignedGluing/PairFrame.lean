module

public import StructureCompetition.SignedGluing.CanonicalPair

/-!
# A smooth readout of the two full coordinate vectors

SIGNED-GLUING.md §3. The two-readout inverse keeps the four cross
coordinates, six product coordinates and six old coefficients of both
readouts. The second vector omits the fixed square term.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def firstFrame (L : Retract) (x : TrialSpace) :=
  decodeFrame L (pairBase x) (coefficients (trialTop x)-coefficients ((pairBase x).T^2))

def secondFrame (L : Retract) (x : TrialSpace) :=
  decodeFrame L (pairBase x) (coefficients (secondTrial x))

variable {x : TrialSpace} {P : Prefix} {L : Retract} {f g : ℝ[X]} {u v : Coords}

theorem PairWindow.first_smooth (h : PairWindow x) (hl : IsUnit (compression L (pairBase x))) :
    ContDiffAt ℝ 1 (firstFrame L) x :=
  h.smooth.decode hl (h.1.first_rule.coefficients.sub h.smooth.top.square.vector)

theorem PairWindow.second_smooth (h : PairWindow x) (hl : IsUnit (compression L (pairBase x))) :
    ContDiffAt ℝ 1 (secondFrame L) x :=
  h.smooth.decode hl h.1.second_rule.coefficients

theorem PairAt.coordinates (h : PairAt P f g) :
    ∃ u v, f = assembly P u ∧ g = frame P v := by
  obtain ⟨a,h₁⟩ := (show WeakPoint P f P.H from ⟨h.first,h.standard.first,
    h.standard.deg1,by simp⟩).assemble
  obtain ⟨M,hM,N,hN,he⟩ := head_below_24 P h.second (h.standard.deg2.trans_lt (by decide))
  obtain ⟨b,z,hz⟩ := head_refine P hM hN
  rw [he] at hz
  refine ⟨a,(quadVector b,rowsVector z,oldVector (g-(P.T*P.operand b+P.rows z))),h₁,?_⟩
  simp only [frame,quad_vector,rows_vector,old_vector_eq hz,add_sub_cancel]

theorem read_first (hl : IsUnit (compression L (pairBase x)))
    (h : trialTop x = assembly (pairBase x) u) : firstFrame L x = u := by
  rw [firstFrame,h,assembly_eq,map_add,add_sub_cancel_left]
  exact decode_frame hl _

theorem read_second (hl : IsUnit (compression L (pairBase x)))
    (h : secondTrial x = frame (pairBase x) v) : secondFrame L x = v := by
  rw [secondFrame,h]
  exact decode_frame hl _

end
end StructureCompetition.SignedGluing
