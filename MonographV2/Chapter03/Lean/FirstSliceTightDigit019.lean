module
public import FirstSliceDirect019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

/- Retain only a proposed integer after conversion to five-bit slots.
A use of a decoded proposal requires the complete reduction theorem. -/
def residueStencil0 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 5) - 1
    v := v ||| (v <<< 16)
    v := v ||| (v <<< 32)
    v := v ||| (v <<< 64)
    v := v ||| (v <<< 128)
    v := v ||| (v <<< 256)
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil1 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 10) - 1
    v := v ||| (v <<< 32)
    v := v ||| (v <<< 64)
    v := v ||| (v <<< 128)
    v := v ||| (v <<< 256)
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil2 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 20) - 1
    v := v ||| (v <<< 64)
    v := v ||| (v <<< 128)
    v := v ||| (v <<< 256)
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil3 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 40) - 1
    v := v ||| (v <<< 128)
    v := v ||| (v <<< 256)
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil4 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 80) - 1
    v := v ||| (v <<< 256)
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil5 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 160) - 1
    v := v ||| (v <<< 512)
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil6 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 320) - 1
    v := v ||| (v <<< 1024)
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil7 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 640) - 1
    v := v ||| (v <<< 2048)
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil8 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 1280) - 1
    v := v ||| (v <<< 4096)
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil9 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 2560) - 1
    v := v ||| (v <<< 8192)
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil10 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 5120) - 1
    v := v ||| (v <<< 16384)
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil11 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 10240) - 1
    v := v ||| (v <<< 32768)
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil12 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 20480) - 1
    v := v ||| (v <<< 65536)
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil13 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 40960) - 1
    v := v ||| (v <<< 131072)
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil14 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 81920) - 1
    v := v ||| (v <<< 262144)
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil15 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 163840) - 1
    v := v ||| (v <<< 524288)
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil16 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 327680) - 1
    v := v ||| (v <<< 1048576)
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil17 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 655360) - 1
    v := v ||| (v <<< 2097152)
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)
def residueStencil18 : ℕ := by
  run_tac
    let mut v : ℕ := (1 <<< 1310720) - 1
    Lean.Elab.Tactic.closeMainGoal `stencil (Lean.mkRawNatLit v)

def openResidue (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1441792)) &&& residueStencil17
  let x := (x ||| (x <<< 720896)) &&& residueStencil16
  let x := (x ||| (x <<< 360448)) &&& residueStencil15
  let x := (x ||| (x <<< 180224)) &&& residueStencil14
  let x := (x ||| (x <<< 90112)) &&& residueStencil13
  let x := (x ||| (x <<< 45056)) &&& residueStencil12
  let x := (x ||| (x <<< 22528)) &&& residueStencil11
  let x := (x ||| (x <<< 11264)) &&& residueStencil10
  let x := (x ||| (x <<< 5632)) &&& residueStencil9
  let x := (x ||| (x <<< 2816)) &&& residueStencil8
  let x := (x ||| (x <<< 1408)) &&& residueStencil7
  let x := (x ||| (x <<< 704)) &&& residueStencil6
  let x := (x ||| (x <<< 352)) &&& residueStencil5
  let x := (x ||| (x <<< 176)) &&& residueStencil4
  let x := (x ||| (x <<< 88)) &&& residueStencil3
  let x := (x ||| (x <<< 44)) &&& residueStencil2
  let x := (x ||| (x <<< 22)) &&& residueStencil1
  let x := (x ||| (x <<< 11)) &&& residueStencil0
  x

def closedResidue (x : ℕ) : ℕ :=
  let x := (x ||| (x >>> 11)) &&& residueStencil1
  let x := (x ||| (x >>> 22)) &&& residueStencil2
  let x := (x ||| (x >>> 44)) &&& residueStencil3
  let x := (x ||| (x >>> 88)) &&& residueStencil4
  let x := (x ||| (x >>> 176)) &&& residueStencil5
  let x := (x ||| (x >>> 352)) &&& residueStencil6
  let x := (x ||| (x >>> 704)) &&& residueStencil7
  let x := (x ||| (x >>> 1408)) &&& residueStencil8
  let x := (x ||| (x >>> 2816)) &&& residueStencil9
  let x := (x ||| (x >>> 5632)) &&& residueStencil10
  let x := (x ||| (x >>> 11264)) &&& residueStencil11
  let x := (x ||| (x >>> 22528)) &&& residueStencil12
  let x := (x ||| (x >>> 45056)) &&& residueStencil13
  let x := (x ||| (x >>> 90112)) &&& residueStencil14
  let x := (x ||| (x >>> 180224)) &&& residueStencil15
  let x := (x ||| (x >>> 360448)) &&& residueStencil16
  let x := (x ||| (x >>> 720896)) &&& residueStencil17
  let x := (x ||| (x >>> 1441792)) &&& residueStencil18

  x

theorem firstFour :
    openResidue (5 + 7*32 + 11*32^2 + 29*32^3) =
      5 + 7*65536 + 11*65536^2 + 29*65536^3 := by decide +kernel

theorem lastFour :
    closedResidue (29*65536^262143+13*65536^262142+3) =
      29*32^262143+13*32^262142+3 := by decide +kernel
#print axioms firstFour
#print axioms lastFour
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
