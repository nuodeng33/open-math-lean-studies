module
public import S193.Fold
meta import S193.Fold
public meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def stream : ℕ := ((1 <<< 228928)-1)/18446744073709551615
def stride : ℕ := 228928
theorem stream_ok : Bound stream 1 := bound_repeated 1 (by decide) 3577 _ (by decide +kernel)
def cap16 : ℕ := 31*(((1 <<< 228928)-1)/65535)
theorem slots_ok : Short.Small cap16 31 := Short.mask_ok 14308 _ (by decide +kernel)

def fiveMask : ℕ := 31*marks
theorem fiveMask_ok : AffineBundle.Window s.dim fiveMask :=
  AffineBundle.window _ _ (by decide +kernel)

theorem directPush {x : ℕ} {xs : List ℕ} (hm : x &&& cap16 = x)
    (hg : Good s (Short.expand stream stride x)) (hr : Short.Bank s stream stride xs) :
    Short.Bank s stream stride (x::xs) := by
  have hp : Good s (Short.expand stream stride (x &&& cap16)) := by rw [hm]; exact hg
  have hz := Short.push (x:=x) slots_ok hp hr
  rw [hm] at hz
  exact hz

/-! Candidate reconstruction for faster elaboration. No equality about
a reconstructed vector is assumed. Issued vector literals must pass the
same full-row check as every other input to the arithmetic trace. -/
def compressRow (z : ℕ) : ℕ :=
  let m := 31*stream
  (z &&& m) + (((z >>> stride) &&& m) <<< 16) +
    (((z >>> (2*stride)) &&& m) <<< 32) + (((z >>> (3*stride)) &&& m) <<< 48)

def shiftedRow (path : List Layer) (v : ℕ) : ℕ :=
  compressRow (action path.reverse (Short.expand stream stride v))

def residueRow (z : ℕ) : ℕ :=
  let m := 31*marks
  let s := (z &&& m) + ((z >>> 5) &&& m) + ((z >>> 10) &&& m) +
    ((z >>> 15) &&& m) + ((z >>> 20) &&& m) + ((z >>> 25) &&& m)
  let r := (s &&& m) + ((s >>> 5) &&& m)
  let c := (r &&& m) + ((r >>> 5) &&& m)
  compressRow (c - 31 * (((c+marks) >>> 5) &&& marks))

def proposedRow {M : Type → Type} [Monad M] (fetch : ℕ → M ℕ)
    (codes : List (ℕ × ℕ)) : M ℕ := do
  let mut total := 0
  for (code,bank) in codes do
    let mut v := code
    let mut x := 0
    for i in [0:64] do
      if v == 0 then break
      let c := v % 32
      if c != 0 then
        let w ← fetch (bank*64+i)
        x := c*w+x
      v := v/32
    total := total + Short.expand stream stride x
  return residueRow total


def proposeShift (pairs : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  compressRow (AffineQuick.actions pairs.reverse (Short.expand stream stride v))

def combine (xs : List ℕ) : ℕ := xs.foldr (fun v z => v+(z <<< 5)) 0

meta def compressedRaw (n : ℕ) : Lean.Elab.Tactic.TacticM ℕ := do
  let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System193 ("rowData" ++ toString n)
  let some e := (← Lean.getConstInfo id).value? | throwError "missing row data"
  let some v := e.consumeMData.rawNatLit? | throwError "expected natural literal"
  return v

noncomputable def rowData0 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v0))
theorem g0 : Good s (Short.expand stream stride rowData0) := by
  rw [show Short.expand stream stride rowData0=v0 by decide +kernel]
  exact p0
noncomputable def rowData1 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v1))
theorem g1 : Good s (Short.expand stream stride rowData1) := by
  rw [show Short.expand stream stride rowData1=v1 by decide +kernel]
  exact p1
noncomputable def rowData2 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v2))
theorem g2 : Good s (Short.expand stream stride rowData2) := by
  rw [show Short.expand stream stride rowData2=v2 by decide +kernel]
  exact p2
noncomputable def rowData3 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v3))
theorem g3 : Good s (Short.expand stream stride rowData3) := by
  rw [show Short.expand stream stride rowData3=v3 by decide +kernel]
  exact p3
noncomputable def rowData4 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v4))
theorem g4 : Good s (Short.expand stream stride rowData4) := by
  rw [show Short.expand stream stride rowData4=v4 by decide +kernel]
  exact p4
noncomputable def rowData5 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v5))
theorem g5 : Good s (Short.expand stream stride rowData5) := by
  rw [show Short.expand stream stride rowData5=v5 by decide +kernel]
  exact p5
noncomputable def rowData6 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v6))
theorem g6 : Good s (Short.expand stream stride rowData6) := by
  rw [show Short.expand stream stride rowData6=v6 by decide +kernel]
  exact p6
noncomputable def rowData7 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v7))
theorem g7 : Good s (Short.expand stream stride rowData7) := by
  rw [show Short.expand stream stride rowData7=v7 by decide +kernel]
  exact p7
noncomputable def rowData8 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v8))
theorem g8 : Good s (Short.expand stream stride rowData8) := by
  rw [show Short.expand stream stride rowData8=v8 by decide +kernel]
  exact p8
noncomputable def rowData9 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v9))
theorem g9 : Good s (Short.expand stream stride rowData9) := by
  rw [show Short.expand stream stride rowData9=v9 by decide +kernel]
  exact p9
noncomputable def rowData10 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v10))
theorem g10 : Good s (Short.expand stream stride rowData10) := by
  rw [show Short.expand stream stride rowData10=v10 by decide +kernel]
  exact p10
noncomputable def rowData11 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v11))
theorem g11 : Good s (Short.expand stream stride rowData11) := by
  rw [show Short.expand stream stride rowData11=v11 by decide +kernel]
  exact p11
noncomputable def rowData12 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v12))
theorem g12 : Good s (Short.expand stream stride rowData12) := by
  rw [show Short.expand stream stride rowData12=v12 by decide +kernel]
  exact p12
noncomputable def rowData13 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v13))
theorem g13 : Good s (Short.expand stream stride rowData13) := by
  rw [show Short.expand stream stride rowData13=v13 by decide +kernel]
  exact p13
noncomputable def rowData14 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v14))
theorem g14 : Good s (Short.expand stream stride rowData14) := by
  rw [show Short.expand stream stride rowData14=v14 by decide +kernel]
  exact p14
noncomputable def rowData15 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v15))
theorem g15 : Good s (Short.expand stream stride rowData15) := by
  rw [show Short.expand stream stride rowData15=v15 by decide +kernel]
  exact p15
noncomputable def rowData16 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v16))
theorem g16 : Good s (Short.expand stream stride rowData16) := by
  rw [show Short.expand stream stride rowData16=v16 by decide +kernel]
  exact p16
noncomputable def rowData17 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v17))
theorem g17 : Good s (Short.expand stream stride rowData17) := by
  rw [show Short.expand stream stride rowData17=v17 by decide +kernel]
  exact p17
noncomputable def rowData18 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v18))
theorem g18 : Good s (Short.expand stream stride rowData18) := by
  rw [show Short.expand stream stride rowData18=v18 by decide +kernel]
  exact p18
noncomputable def rowData19 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v19))
theorem g19 : Good s (Short.expand stream stride rowData19) := by
  rw [show Short.expand stream stride rowData19=v19 by decide +kernel]
  exact p19
noncomputable def rowData20 : ℕ := by
  run_tac
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit (compressRow v20))
theorem g20 : Good s (Short.expand stream stride rowData20) := by
  rw [show Short.expand stream stride rowData20=v20 by decide +kernel]
  exact p20
#print axioms directPush
#print axioms g20
end MultiplicationBudget.BReflection.TransferWide.System193
