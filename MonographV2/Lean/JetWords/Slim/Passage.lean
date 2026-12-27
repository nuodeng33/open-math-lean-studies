import JetWords.Slim.Graph
import JetWords.Engine
import SevenOriginalGraphData
import SixTauGraphSemanticsBase

/-! Restore the interval-library types only after the integer calculation.
    Each instruction, including the sign and validity check, is preserved. -/
namespace JetWords.Slim
set_option maxRecDepth 72000
set_option maxHeartbeats 0

def Input.lift (x : Input) : JetWords.Input := ⟨x.center,x.coeff⟩
def State.lift (s : State) : JetWords.State := ⟨s.count,s.store,s.ok⟩
def Test.lift (d : Test) : JetWords.Test :=
  ⟨d.arity,d.offset,d.matrix,d.denominator,d.radius,d.guard⟩

def GraphOp.lift : GraphOp → ChapterSixVolume.GraphOp
  | .input i => .input i
  | .const a b => .const a b
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

private theorem input_at (data : Array Input) (i : ℕ) :
    (data.map Input.lift).getD i default = (data.getD i default).lift := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases data[i]? <;> rfl

theorem push_lift (m : Layout) (data : Array Input) (s : State) (op : GraphOp) :
    JetWords.pushNode m (data.map Input.lift) s.lift op.lift = (pushNode m data s op).lift := by
  have h : JetWords.opValue m (data.map Input.lift) s.lift op.lift = opValue m data s op := by
    cases op with
    | input j =>
      simp only [GraphOp.lift, JetWords.opValue, opValue, input_at]
      rfl
    | _ => rfl
  have hv : JetWords.validOp s.lift.count op.lift = validOp s.count op := by
    cases op <;> rfl
  unfold JetWords.pushNode pushNode
  rw [h,hv]
  rfl

theorem fold_lift (m : Layout) (xs : Array Input) (steps : List GraphOp) (s : State) :
    (steps.map GraphOp.lift).foldl (JetWords.pushNode m (xs.map Input.lift)) s.lift =
    (steps.foldl (pushNode m xs) s).lift := by
  induction steps generalizing s with
  | nil => rfl
  | cons a steps ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,push_lift,ih]

theorem evaluate_lift (m : Layout) (xs : Array Input) (ops : Array GraphOp) :
    JetWords.evaluate m (xs.map Input.lift) (ops.map GraphOp.lift) =
      (evaluate m xs ops).lift := by
  unfold evaluate JetWords.evaluate
  rw [Array.toList_map]
  exact fold_lift m xs ops.toList start

theorem accepts_lift (m : Layout) (xs : Array Input) (ops : Array GraphOp)
    (ends : Array ℕ) (d : Test) :
    JetWords.accepts m (xs.map Input.lift) (ops.map GraphOp.lift) ends d.lift =
      accepts m xs ops ends d := by
  dsimp only [JetWords.accepts,accepts]
  rw [evaluate_lift, Array.size_map]
  rfl

theorem cone_instructions :
    sevenConeOps.map GraphOp.lift = ChapterSixVolume.sevenConeOps := by
  apply Array.ext'
  rw [Array.toList_map]
  decide +kernel

theorem cube_instructions :
    sevenCubeOps.map GraphOp.lift = ChapterSixVolume.sevenCubeOps := by
  apply Array.ext'
  rw [Array.toList_map]
  decide +kernel

theorem cone_transfer {m : Layout} {xs : Array Input} {d : Test}
    (hp : accepts m xs sevenConeOps sevenConeEnds d = true) :
    JetWords.accepts m (xs.map Input.lift) ChapterSixVolume.sevenConeOps
      ChapterSixVolume.sevenConeEnds d.lift = true := by
  rw [← cone_instructions, accepts_lift]
  exact hp

theorem cube_transfer {m : Layout} {xs : Array Input} {d : Test}
    (hp : accepts m xs sevenCubeOps sevenCubeEnds d = true) :
    JetWords.accepts m (xs.map Input.lift) ChapterSixVolume.sevenCubeOps
      ChapterSixVolume.sevenCubeEnds d.lift = true := by
  rw [← cube_instructions, accepts_lift]
  exact hp

#print axioms accepts_lift
#print axioms cone_instructions
#print axioms cube_instructions
#print axioms cone_transfer
#print axioms cube_transfer
end JetWords.Slim
