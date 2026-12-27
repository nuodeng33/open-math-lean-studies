module
public import S193.RouteD
meta import S193.RouteD
meta import S193.Short
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000
noncomputable def u0 : ℕ := Short.expand stream stride rowData0
noncomputable def u1 : ℕ := Short.expand stream stride rowData1
noncomputable def u2 : ℕ := Short.expand stream stride rowData2
noncomputable def u3 : ℕ := Short.expand stream stride rowData3
noncomputable def u4 : ℕ := Short.expand stream stride rowData4
noncomputable def u5 : ℕ := Short.expand stream stride rowData5
noncomputable def u6 : ℕ := Short.expand stream stride rowData6
noncomputable def u7 : ℕ := Short.expand stream stride rowData7
noncomputable def u8 : ℕ := Short.expand stream stride rowData8
noncomputable def u9 : ℕ := Short.expand stream stride rowData9
noncomputable def u10 : ℕ := Short.expand stream stride rowData10
noncomputable def u11 : ℕ := Short.expand stream stride rowData11
noncomputable def u12 : ℕ := Short.expand stream stride rowData12
noncomputable def u13 : ℕ := Short.expand stream stride rowData13
noncomputable def u14 : ℕ := Short.expand stream stride rowData14
noncomputable def u15 : ℕ := Short.expand stream stride rowData15
noncomputable def u16 : ℕ := Short.expand stream stride rowData16
noncomputable def u17 : ℕ := Short.expand stream stride rowData17
noncomputable def u18 : ℕ := Short.expand stream stride rowData18
noncomputable def u19 : ℕ := Short.expand stream stride rowData19
noncomputable def u20 : ℕ := Short.expand stream stride rowData20
noncomputable def rowData21 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x8,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u21 : ℕ := Short.expand stream stride rowData21
noncomputable def rowData22 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x300,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u22 : ℕ := Short.expand stream stride rowData22
noncomputable def rowData23 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u23 : ℕ := Short.expand stream stride rowData23
noncomputable def rowData24 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u24 : ℕ := Short.expand stream stride rowData24
noncomputable def rowData25 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xee00e00000000000000000000002800,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u25 : ℕ := Short.expand stream stride rowData25
noncomputable def rowData26 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u26 : ℕ := Short.expand stream stride rowData26
noncomputable def rowData27 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 26)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u27 : ℕ := Short.expand stream stride rowData27
noncomputable def rowData28 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u28 : ℕ := Short.expand stream stride rowData28
noncomputable def rowData29 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 28)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u29 : ℕ := Short.expand stream stride rowData29
noncomputable def rowData30 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 28)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u30 : ℕ := Short.expand stream stride rowData30
noncomputable def rowData31 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u31 : ℕ := Short.expand stream stride rowData31
noncomputable def rowData32 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 31)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u32 : ℕ := Short.expand stream stride rowData32
noncomputable def rowData33 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 31)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u33 : ℕ := Short.expand stream stride rowData33
noncomputable def rowData34 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 31)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u34 : ℕ := Short.expand stream stride rowData34
noncomputable def rowData35 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u35 : ℕ := Short.expand stream stride rowData35
noncomputable def rowData36 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u36 : ℕ := Short.expand stream stride rowData36
noncomputable def rowData37 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x147284edc6f2d4800024000000000000000000034000000,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u37 : ℕ := Short.expand stream stride rowData37
noncomputable def rowData38 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u38 : ℕ := Short.expand stream stride rowData38
noncomputable def rowData39 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x740000000000000004de038000000000000000000000a0000,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u39 : ℕ := Short.expand stream stride rowData39
noncomputable def rowData40 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 23)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u40 : ℕ := Short.expand stream stride rowData40
noncomputable def rowData41 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 24)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u41 : ℕ := Short.expand stream stride rowData41
noncomputable def rowData42 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 24)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u42 : ℕ := Short.expand stream stride rowData42
noncomputable def rowData43 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 38)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u43 : ℕ := Short.expand stream stride rowData43
noncomputable def rowData44 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 38)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u44 : ℕ := Short.expand stream stride rowData44
noncomputable def rowData45 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u45 : ℕ := Short.expand stream stride rowData45
noncomputable def rowData46 : ℕ := by
  run_tac
    let v := proposeShift gatePath8 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u46 : ℕ := Short.expand stream stride rowData46
noncomputable def rowData47 : ℕ := by
  run_tac
    let v := proposeShift gatePath9 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u47 : ℕ := Short.expand stream stride rowData47
noncomputable def rowData48 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u48 : ℕ := Short.expand stream stride rowData48
noncomputable def rowData49 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u49 : ℕ := Short.expand stream stride rowData49
noncomputable def rowData50 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u50 : ℕ := Short.expand stream stride rowData50
noncomputable def rowData51 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u51 : ℕ := Short.expand stream stride rowData51
noncomputable def rowData52 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x2d9739428f82cd6ac800000000000000051f03400000000000000000000500000,0)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u52 : ℕ := Short.expand stream stride rowData52
noncomputable def rowData53 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 27)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u53 : ℕ := Short.expand stream stride rowData53
noncomputable def rowData54 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 29)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u54 : ℕ := Short.expand stream stride rowData54
noncomputable def rowData55 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 30)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u55 : ℕ := Short.expand stream stride rowData55
noncomputable def rowData56 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 30)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u56 : ℕ := Short.expand stream stride rowData56
noncomputable def rowData57 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 32)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u57 : ℕ := Short.expand stream stride rowData57
noncomputable def rowData58 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 33)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u58 : ℕ := Short.expand stream stride rowData58
noncomputable def rowData59 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 33)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u59 : ℕ := Short.expand stream stride rowData59
noncomputable def rowData60 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 34)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u60 : ℕ := Short.expand stream stride rowData60
noncomputable def rowData61 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 34)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u61 : ℕ := Short.expand stream stride rowData61
noncomputable def rowData62 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 34)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u62 : ℕ := Short.expand stream stride rowData62
noncomputable def rowData63 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 31)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u63 : ℕ := Short.expand stream stride rowData63
noncomputable def rowData64 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 35)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u64 : ℕ := Short.expand stream stride rowData64
noncomputable def rowData65 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 35)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u65 : ℕ := Short.expand stream stride rowData65
noncomputable def rowData66 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 35)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u66 : ℕ := Short.expand stream stride rowData66
noncomputable def rowData67 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 36)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u67 : ℕ := Short.expand stream stride rowData67
noncomputable def rowData68 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 36)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u68 : ℕ := Short.expand stream stride rowData68
noncomputable def rowData69 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 36)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u69 : ℕ := Short.expand stream stride rowData69
noncomputable def rowData70 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u70 : ℕ := Short.expand stream stride rowData70
noncomputable def rowData71 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u71 : ℕ := Short.expand stream stride rowData71
noncomputable def rowData72 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u72 : ℕ := Short.expand stream stride rowData72
noncomputable def rowData73 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xd8ae9b873e8df40000000000000000002aa25613790cbd4000064000000000000000030000000000,0), (0x1d7116f1b092,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u73 : ℕ := Short.expand stream stride rowData73
noncomputable def rowData74 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 40)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u74 : ℕ := Short.expand stream stride rowData74
noncomputable def rowData75 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 41)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u75 : ℕ := Short.expand stream stride rowData75
noncomputable def rowData76 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 42)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u76 : ℕ := Short.expand stream stride rowData76
noncomputable def rowData77 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 42)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u77 : ℕ := Short.expand stream stride rowData77
noncomputable def rowData78 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 38)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u78 : ℕ := Short.expand stream stride rowData78
noncomputable def rowData79 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 45)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u79 : ℕ := Short.expand stream stride rowData79
noncomputable def rowData80 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 45)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u80 : ℕ := Short.expand stream stride rowData80
noncomputable def rowData81 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u81 : ℕ := Short.expand stream stride rowData81
noncomputable def rowData82 : ℕ := by
  run_tac
    let v := proposeShift gatePath7 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u82 : ℕ := Short.expand stream stride rowData82
noncomputable def rowData83 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u83 : ℕ := Short.expand stream stride rowData83
noncomputable def rowData84 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u84 : ℕ := Short.expand stream stride rowData84
noncomputable def rowData85 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u85 : ℕ := Short.expand stream stride rowData85
noncomputable def rowData86 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u86 : ℕ := Short.expand stream stride rowData86
noncomputable def rowData87 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u87 : ℕ := Short.expand stream stride rowData87
noncomputable def rowData88 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u88 : ℕ := Short.expand stream stride rowData88
noncomputable def rowData89 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 48)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u89 : ℕ := Short.expand stream stride rowData89
noncomputable def rowData90 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 49)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u90 : ℕ := Short.expand stream stride rowData90
noncomputable def rowData91 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 49)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u91 : ℕ := Short.expand stream stride rowData91
noncomputable def rowData92 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u92 : ℕ := Short.expand stream stride rowData92
noncomputable def rowData93 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u93 : ℕ := Short.expand stream stride rowData93
noncomputable def rowData94 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 50)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u94 : ℕ := Short.expand stream stride rowData94
noncomputable def rowData95 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 51)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u95 : ℕ := Short.expand stream stride rowData95
noncomputable def rowData96 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 51)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u96 : ℕ := Short.expand stream stride rowData96
noncomputable def rowData97 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u97 : ℕ := Short.expand stream stride rowData97
noncomputable def rowData98 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u98 : ℕ := Short.expand stream stride rowData98
noncomputable def rowData99 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u99 : ℕ := Short.expand stream stride rowData99
noncomputable def rowData100 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 52)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u100 : ℕ := Short.expand stream stride rowData100
noncomputable def rowData101 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x15ea931bd5f795cc6c140000000000000028f8824000000000000000005c0000000,0), (0x455b4b40fa88c9b389b23e87d55274e45c000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u101 : ℕ := Short.expand stream stride rowData101
noncomputable def rowData102 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 43)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u102 : ℕ := Short.expand stream stride rowData102
noncomputable def rowData103 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 44)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u103 : ℕ := Short.expand stream stride rowData103
noncomputable def rowData104 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 44)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u104 : ℕ := Short.expand stream stride rowData104
noncomputable def rowData105 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 45)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u105 : ℕ := Short.expand stream stride rowData105
noncomputable def rowData106 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u106 : ℕ := Short.expand stream stride rowData106
noncomputable def rowData107 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u107 : ℕ := Short.expand stream stride rowData107
noncomputable def rowData108 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u108 : ℕ := Short.expand stream stride rowData108
noncomputable def rowData109 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u109 : ℕ := Short.expand stream stride rowData109
noncomputable def rowData110 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x7df4cde1805e0ae1f380000000000000007d203a00000000000000006800000000,0), (0x1f56c918d91cac61cca1155dac50c44d924bd50493b0c8000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u110 : ℕ := Short.expand stream stride rowData110
noncomputable def rowData111 : ℕ := by
  run_tac
    let v := proposeShift gatePath10 (← compressedRaw 22)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u111 : ℕ := Short.expand stream stride rowData111
noncomputable def rowData112 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x5000000000000000031181a00000000000000000000000000,0), (0xe00000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u112 : ℕ := Short.expand stream stride rowData112
noncomputable def rowData113 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u113 : ℕ := Short.expand stream stride rowData113
noncomputable def rowData114 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x1900000000000000000000000000000000000000000000000000000000000000000,0), (0xd2000000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u114 : ℕ := Short.expand stream stride rowData114
noncomputable def rowData115 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u115 : ℕ := Short.expand stream stride rowData115
noncomputable def rowData116 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x902a0000000000050000000000000000000000000000000000000000000000000,0), (0x535eb000000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u116 : ℕ := Short.expand stream stride rowData116
noncomputable def rowData117 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u117 : ℕ := Short.expand stream stride rowData117
noncomputable def rowData118 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x102c03380a000009ec000000000000002a0003000000000000000000000000000,0), (0x2ac0758b000000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u118 : ℕ := Short.expand stream stride rowData118
noncomputable def rowData119 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 21)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u119 : ℕ := Short.expand stream stride rowData119
noncomputable def rowData120 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u120 : ℕ := Short.expand stream stride rowData120
noncomputable def rowData121 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xb18acc40200000a880000000000000005a000200000000000000000000000000,0), (0x15c981c078ce000000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u121 : ℕ := Short.expand stream stride rowData121
noncomputable def rowData122 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u122 : ℕ := Short.expand stream stride rowData122
noncomputable def rowData123 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xd09903480001000460000000000000002a0000a00000000000000000000000000,0), (0x6d00078160143b000000000000000000000000000000000000000000000000000000000000,1)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u123 : ℕ := Short.expand stream stride rowData123
noncomputable def rowData124 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u124 : ℕ := Short.expand stream stride rowData124
noncomputable def rowData125 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u125 : ℕ := Short.expand stream stride rowData125
noncomputable def rowData126 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u126 : ℕ := Short.expand stream stride rowData126
noncomputable def rowData127 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u127 : ℕ := Short.expand stream stride rowData127
noncomputable def rowData128 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u128 : ℕ := Short.expand stream stride rowData128
noncomputable def rowData129 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u129 : ℕ := Short.expand stream stride rowData129
noncomputable def rowData130 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x980000000000000e00000000000000003a0000000000000000000000000000000,0), (0xa682de01c000819050c0001800000000000755e00002600000000000000000000000000000000000,1), (0xb0,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u130 : ℕ := Short.expand stream stride rowData130
noncomputable def rowData131 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 119)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u131 : ℕ := Short.expand stream stride rowData131
noncomputable def rowData132 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 119)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u132 : ℕ := Short.expand stream stride rowData132
noncomputable def rowData133 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u133 : ℕ := Short.expand stream stride rowData133
noncomputable def rowData134 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u134 : ℕ := Short.expand stream stride rowData134
noncomputable def rowData135 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u135 : ℕ := Short.expand stream stride rowData135
noncomputable def rowData136 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xd0020df000000002740000000000000027a000c00000000000000000000000000,0), (0x34f57030070816020e400000f000000000d28c0002140000ed80600001202400000000000000000,1), (0x1f2ea7bc1c,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u136 : ℕ := Short.expand stream stride rowData136
noncomputable def rowData137 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u137 : ℕ := Short.expand stream stride rowData137
noncomputable def rowData138 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x700000000000000900000000000000000c0000000000000000000000000000000,0), (0x390de382e00401e066ea01060000000000091580001f200000000000000000000000000000000000,1), (0x37e182600780a,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u138 : ℕ := Short.expand stream stride rowData138
noncomputable def rowData139 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u139 : ℕ := Short.expand stream stride rowData139
noncomputable def rowData140 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u140 : ℕ := Short.expand stream stride rowData140
noncomputable def rowData141 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x882e0e840000000124000000000000002bd000800000000000000000000000000,0), (0x1ea52a00c089819003cf003a0700000000078a600035e0001e482e00001703000000000000000000,1), (0x320769d8180cf418,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u141 : ℕ := Short.expand stream stride rowData141
noncomputable def rowData142 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u142 : ℕ := Short.expand stream stride rowData142
noncomputable def rowData143 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x12056800000009c40000000000000034a001600000000000000000000000000,0), (0x6ea64582e0464170063a00120b800000240e5ca00000100005881200000900800000000000000000,1), (0x34a75c80120180f3018,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u143 : ℕ := Short.expand stream stride rowData143
noncomputable def rowData144 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u144 : ℕ := Short.expand stream stride rowData144
noncomputable def rowData145 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xe8020e400000000a500000000000000025c003200000000000000000000000000,0), (0xc8344e03805cc16045ad001204800000000cac000035200001500a00000901000000000000000000,1), (0x1e7849b4d81d582c7b6c08,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u145 : ℕ := Short.expand stream stride rowData145
noncomputable def rowData146 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u146 : ℕ := Short.expand stream stride rowData146
noncomputable def rowData147 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xe0260af00000000b0800000000000000314002c00000000000000000000000000,0), (0x4a4c3902c030804005630008048000000000efa00005c0001be81130000d04800000000000000000,1), (0x3060be3123d40080220cd00a,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u147 : ℕ := Short.expand stream stride rowData147
noncomputable def rowData148 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 78)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u148 : ℕ := Short.expand stream stride rowData148
noncomputable def rowData149 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 78)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u149 : ℕ := Short.expand stream stride rowData149
noncomputable def rowData150 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u150 : ℕ := Short.expand stream stride rowData150
noncomputable def rowData151 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 48)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u151 : ℕ := Short.expand stream stride rowData151
noncomputable def rowData152 : ℕ := by
  run_tac
    let v := proposeShift gatePath10 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u152 : ℕ := Short.expand stream stride rowData152
noncomputable def rowData153 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 113)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u153 : ℕ := Short.expand stream stride rowData153
noncomputable def rowData154 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u154 : ℕ := Short.expand stream stride rowData154
noncomputable def rowData155 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x1326fd4814024007bc000000000000002e4003600000000000000000000000000,0), (0xd36efb0040da80302796003206001500000cf338ec565a6f8de0161003bb01400000000000000000,1), (0x1dee8b8e5802200f6705580e301c68001b,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u155 : ℕ := Short.expand stream stride rowData155
noncomputable def rowData156 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 25)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u156 : ℕ := Short.expand stream stride rowData156
noncomputable def rowData157 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 97)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u157 : ℕ := Short.expand stream stride rowData157
noncomputable def rowData158 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 98)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u158 : ℕ := Short.expand stream stride rowData158
noncomputable def rowData159 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 99)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u159 : ℕ := Short.expand stream stride rowData159
noncomputable def rowData160 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 39)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u160 : ℕ := Short.expand stream stride rowData160
noncomputable def rowData161 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 124)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u161 : ℕ := Short.expand stream stride rowData161
noncomputable def rowData162 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 133)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u162 : ℕ := Short.expand stream stride rowData162
noncomputable def rowData163 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 125)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u163 : ℕ := Short.expand stream stride rowData163
noncomputable def rowData164 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 112)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u164 : ℕ := Short.expand stream stride rowData164
noncomputable def rowData165 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u165 : ℕ := Short.expand stream stride rowData165
noncomputable def rowData166 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u166 : ℕ := Short.expand stream stride rowData166
noncomputable def rowData167 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u167 : ℕ := Short.expand stream stride rowData167
noncomputable def rowData168 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u168 : ℕ := Short.expand stream stride rowData168
noncomputable def rowData169 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u169 : ℕ := Short.expand stream stride rowData169
noncomputable def rowData170 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u170 : ℕ := Short.expand stream stride rowData170
noncomputable def rowData171 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u171 : ℕ := Short.expand stream stride rowData171
noncomputable def rowData172 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u172 : ℕ := Short.expand stream stride rowData172
noncomputable def rowData173 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u173 : ℕ := Short.expand stream stride rowData173
noncomputable def rowData174 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u174 : ℕ := Short.expand stream stride rowData174
noncomputable def rowData175 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u175 : ℕ := Short.expand stream stride rowData175
noncomputable def rowData176 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u176 : ℕ := Short.expand stream stride rowData176
noncomputable def rowData177 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u177 : ℕ := Short.expand stream stride rowData177
noncomputable def rowData178 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u178 : ℕ := Short.expand stream stride rowData178
noncomputable def rowData179 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u179 : ℕ := Short.expand stream stride rowData179
noncomputable def rowData180 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u180 : ℕ := Short.expand stream stride rowData180
noncomputable def rowData181 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u181 : ℕ := Short.expand stream stride rowData181
noncomputable def rowData182 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u182 : ℕ := Short.expand stream stride rowData182
noncomputable def rowData183 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u183 : ℕ := Short.expand stream stride rowData183
noncomputable def rowData184 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u184 : ℕ := Short.expand stream stride rowData184
noncomputable def rowData185 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xe80000000000000e80000000000000000a0000000000000000000000000000000,0), (0x88d6f280800281b06fce00060000000000097000001f900000000000000000000000000000000000,1), (0x13855ef8a0933a1e828d99178a49f436ea905d0d6000000902a0403c00341cc004003006,2)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u185 : ℕ := Short.expand stream stride rowData185
noncomputable def rowData186 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 132)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u186 : ℕ := Short.expand stream stride rowData186
noncomputable def rowData187 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 119)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u187 : ℕ := Short.expand stream stride rowData187
noncomputable def rowData188 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 45)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u188 : ℕ := Short.expand stream stride rowData188
noncomputable def rowData189 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 45)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u189 : ℕ := Short.expand stream stride rowData189
noncomputable def rowData190 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u190 : ℕ := Short.expand stream stride rowData190
noncomputable def rowData191 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u191 : ℕ := Short.expand stream stride rowData191
noncomputable def rowData192 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u192 : ℕ := Short.expand stream stride rowData192
noncomputable def rowData193 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u193 : ℕ := Short.expand stream stride rowData193
noncomputable def rowData194 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u194 : ℕ := Short.expand stream stride rowData194
noncomputable def rowData195 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u195 : ℕ := Short.expand stream stride rowData195
noncomputable def rowData196 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u196 : ℕ := Short.expand stream stride rowData196
noncomputable def rowData197 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 88)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u197 : ℕ := Short.expand stream stride rowData197
noncomputable def rowData198 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 88)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u198 : ℕ := Short.expand stream stride rowData198
noncomputable def rowData199 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u199 : ℕ := Short.expand stream stride rowData199
noncomputable def rowData200 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u200 : ℕ := Short.expand stream stride rowData200
noncomputable def rowData201 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u201 : ℕ := Short.expand stream stride rowData201
noncomputable def rowData202 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 92)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u202 : ℕ := Short.expand stream stride rowData202
noncomputable def rowData203 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 93)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u203 : ℕ := Short.expand stream stride rowData203
noncomputable def rowData204 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 109)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u204 : ℕ := Short.expand stream stride rowData204
noncomputable def rowData205 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u205 : ℕ := Short.expand stream stride rowData205
noncomputable def rowData206 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x581a0f02e0000009240000000000000006e001800000000000000000000000000,0), (0x447d1b80008481d05c7000020d834000000bd880000ac0000d900000248b01800000000000000000,1), (0x7456cb2d5b64500deea95719cf09c52a5d522eea59e424ca60040c0900c0c010007404e81ad42c05,2), (0x28de2a18d4d69c67d6,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u206 : ℕ := Short.expand stream stride rowData206
private noncomputable def inboundM0D0T0 : ℕ := combine [u21, u22, u26, u28, u31, u23, u24, u38, u27, u29, u30, u32]
private noncomputable def outgoingM0D0T0 : ℕ := combine [u23, u26, u27, u29, u32, u40, u41, u43, u53, u54, u55, u57]
private theorem routeM0D0T0 : AffineBundle.Follows s 1 inboundM0D0T0 outgoingM0D0T0 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D0T1 : ℕ := combine [u33, u34, u35, u36, u40, u41, u42, u45, u46, u47, u43, u44]
private noncomputable def outgoingM0D0T1 : ℕ := combine [u58, u60, u64, u67, u74, u75, u76, u79, u83, u86, u102, u103]
private theorem routeM0D0T1 : AffineBundle.Follows s 1 inboundM0D0T1 outgoingM0D0T1 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D0T2 : ℕ := combine [u81, u112, u39, u25, u123, u121, u118, u116, u48, u155]
private noncomputable def outgoingM0D0T2 : ℕ := combine [u106, u117, u120, u122, u134, u139, u144, u146, u151, u205]
private theorem routeM0D0T2 : AffineBundle.Follows s 1 inboundM0D0T2 outgoingM0D0T2 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D1T0 : ℕ := combine [u21, u22, u28, u31, u24, u38, u25, u39, u30, u33, u34, u35]
private noncomputable def outgoingM0D1T0 : ℕ := combine [u24, u28, u30, u33, u42, u44, u48, u50, u56, u59, u61, u65]
private theorem routeM0D1T0 : AffineBundle.Follows s 32 inboundM0D1T0 outgoingM0D1T0 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D1T1 : ℕ := combine [u36, u37, u42, u45, u46, u47, u48, u49, u50, u51, u44, u81]
private noncomputable def outgoingM0D1T1 : ℕ := combine [u68, u71, u77, u80, u84, u87, u89, u90, u94, u95, u104, u107]
private theorem routeM0D1T1 : AffineBundle.Follows s 32 inboundM0D1T1 outgoingM0D1T1 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D1T2 : ℕ := combine [u112, u123, u119, u118, u121, u116, u78, u155, u108, u82, u88]
private noncomputable def outgoingM0D1T2 : ℕ := combine [u115, u129, u131, u137, u140, u142, u148, u183, u191, u192, u197]
private theorem routeM0D1T2 : AffineBundle.Follows s 32 inboundM0D1T2 outgoingM0D1T2 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D2T0 : ℕ := combine [u22, u31, u21, u25, u39, u34, u35, u36, u37, u38, u46, u47]
private noncomputable def outgoingM0D2T0 : ℕ := combine [u31, u34, u38, u49, u51, u62, u66, u69, u72, u78, u85, u88]
private theorem routeM0D2T0 : AffineBundle.Follows s 1024 inboundM0D2T0 outgoingM0D2T0 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D2T1 : ℕ := combine [u49, u51, u52, u45, u112, u116, u118, u121, u119, u123, u78, u81]
private noncomputable def outgoingM0D2T1 : ℕ := combine [u91, u96, u100, u105, u113, u126, u127, u128, u132, u135, u149, u150]
private theorem routeM0D2T1 : AffineBundle.Follows s 1024 inboundM0D2T1 outgoingM0D2T1 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D2T2 : ℕ := combine [u113, u114, u97, u98, u99, u124, u133, u125, u143, u145, u147, u155]
private noncomputable def outgoingM0D2T2 : ℕ := combine [u153, u154, u157, u158, u159, u161, u162, u163, u180, u181, u182, u184]
private theorem routeM0D2T2 : AffineBundle.Follows s 1024 inboundM0D2T2 outgoingM0D2T2 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D2T3 : ℕ := combine [u132, u82, u88, u92, u93, u109]
private noncomputable def outgoingM0D2T3 : ℕ := combine [u186, u193, u198, u202, u203, u204]
private theorem routeM0D2T3 : AffineBundle.Follows s 1024 inboundM0D2T3 outgoingM0D2T3 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D4T0 : ℕ := combine [u22, u21, u25, u39, u112, u114, u116, u118, u121, u123, u45, u46]
private noncomputable def outgoingM0D4T0 : ℕ := combine [u35, u45, u93, u98, u133, u166, u169, u172, u175, u178, u189, u195]
private theorem routeM0D4T0 : AffineBundle.Follows s 1048576 inboundM0D4T0 outgoingM0D4T0 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D5T0 : ℕ := combine [u22, u21, u39, u25, u112, u114, u116, u118, u121, u123, u46, u47]
private noncomputable def outgoingM0D5T0 : ℕ := combine [u36, u81, u99, u109, u125, u167, u170, u173, u176, u179, u196, u201]
private theorem routeM0D5T0 : AffineBundle.Follows s 33554432 inboundM0D5T0 outgoingM0D5T0 :=
  AffineBundle.follow readyGate5 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D3T0 : ℕ := combine [u31, u25, u39, u21, u112, u114, u116, u118, u121, u123, u119, u45]
private noncomputable def outgoingM0D3T0 : ℕ := combine [u63, u92, u97, u119, u124, u165, u168, u171, u174, u177, u187, u188]
private theorem routeM0D3T0 : AffineBundle.Follows s 32768 inboundM0D3T0 outgoingM0D3T0 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D3T1 : ℕ := combine [u81, u46, u47]
private noncomputable def outgoingM0D3T1 : ℕ := combine [u190, u194, u199]
private theorem routeM0D3T1 : AffineBundle.Follows s 32768 inboundM0D3T1 outgoingM0D3T1 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D6T0 : ℕ := combine [u22, u21, u25, u39, u112]
private noncomputable def outgoingM0D6T0 : ℕ := combine [u70, u108, u156, u160, u164]
private theorem routeM0D6T0 : AffineBundle.Follows s 1073741824 inboundM0D6T0 outgoingM0D6T0 :=
  AffineBundle.follow readyGate6 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM0D10T0 : ℕ := combine [u22, u37]
private noncomputable def outgoingM0D10T0 : ℕ := combine [u111, u152]
private theorem routeM0D10T0 : AffineBundle.Follows s 1125899906842624 inboundM0D10T0 outgoingM0D10T0 :=
  AffineBundle.follow readyGate10 (by decide +kernel) (by decide +kernel)
theorem g21 : Good s u21 :=
  Short.verify (d:=stride) hs stream_ok u21 [] (Packet.add 8 g0 (partial_zero s)) (by decide +kernel)
theorem g22 : Good s u22 :=
  Short.verify (d:=stride) hs stream_ok u22 [] (Packet.add 24 g1 (partial_zero s)) (by decide +kernel)
theorem g23 : Good s u23 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 0 (by decide) u23 g21 (by decide +kernel) (by decide +kernel)
theorem g24 : Good s u24 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 0 (by decide) u24 g21 (by decide +kernel) (by decide +kernel)
theorem g25 : Good s u25 :=
  Short.verify (d:=stride) hs stream_ok u25 [] (Packet.add 10 g2 (Packet.add 7 g21 (Packet.add 28 g23 (Packet.add 14 g24 (partial_zero s))))) (by decide +kernel)
theorem g26 : Good s u26 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 5 (by decide) u26 g22 (by decide +kernel) (by decide +kernel)
theorem g27 : Good s u27 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 10 (by decide) u27 g26 (by decide +kernel) (by decide +kernel)
theorem g28 : Good s u28 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 5 (by decide) u28 g22 (by decide +kernel) (by decide +kernel)
theorem g29 : Good s u29 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 15 (by decide) u29 g28 (by decide +kernel) (by decide +kernel)
theorem g30 : Good s u30 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 10 (by decide) u30 g28 (by decide +kernel) (by decide +kernel)
theorem g31 : Good s u31 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 0 (by decide) u31 g22 (by decide +kernel) (by decide +kernel)
theorem g32 : Good s u32 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 20 (by decide) u32 g31 (by decide +kernel) (by decide +kernel)
theorem g33 : Good s u33 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 15 (by decide) u33 g31 (by decide +kernel) (by decide +kernel)
theorem g34 : Good s u34 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 5 (by decide) u34 g31 (by decide +kernel) (by decide +kernel)
theorem g35 : Good s u35 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 0 (by decide) u35 g22 (by decide +kernel) (by decide +kernel)
theorem g36 : Good s u36 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 0 (by decide) u36 g22 (by decide +kernel) (by decide +kernel)
theorem g37 : Good s u37 :=
  Short.verify (d:=stride) hs stream_ok u37 [] (Packet.join (Packet.add 26 g5 (Packet.add 9 g22 (Packet.add 18 g26 (Packet.add 26 g27 (Packet.add 18 g28 (Packet.add 23 g29 (Packet.add 17 g30 (Packet.add 27 g31 (Packet.add 14 g32 (Packet.add 2 g33 (Packet.add 10 g34 (Packet.add 14 g35 (partial_zero s))))))))))))) (Packet.add 20 g36 (partial_zero s))) (by decide +kernel)
theorem g38 : Good s u38 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 10 (by decide) u38 g21 (by decide +kernel) (by decide +kernel)
theorem g39 : Good s u39 :=
  Short.verify (d:=stride) hs stream_ok u39 [] (Packet.add 20 g3 (Packet.add 28 g21 (Packet.add 28 g23 (Packet.add 13 g24 (Packet.add 29 g38 (Packet.add 2 g25 (partial_zero s))))))) (by decide +kernel)
theorem g40 : Good s u40 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 25 (by decide) u40 g23 (by decide +kernel) (by decide +kernel)
theorem g41 : Good s u41 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 30 (by decide) u41 g24 (by decide +kernel) (by decide +kernel)
theorem g42 : Good s u42 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 20 (by decide) u42 g24 (by decide +kernel) (by decide +kernel)
theorem g43 : Good s u43 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 35 (by decide) u43 g38 (by decide +kernel) (by decide +kernel)
theorem g44 : Good s u44 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 25 (by decide) u44 g38 (by decide +kernel) (by decide +kernel)
theorem g45 : Good s u45 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 5 (by decide) u45 g21 (by decide +kernel) (by decide +kernel)
theorem g46 : Good s u46 :=
  AffineQuick.move hs ready readyGate8 u46 g22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g47 : Good s u47 :=
  AffineQuick.move hs ready readyGate9 u47 g22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g48 : Good s u48 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 30 (by decide) u48 g25 (by decide +kernel) (by decide +kernel)
theorem g49 : Good s u49 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 15 (by decide) u49 g25 (by decide +kernel) (by decide +kernel)
theorem g50 : Good s u50 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 35 (by decide) u50 g39 (by decide +kernel) (by decide +kernel)
theorem g51 : Good s u51 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 20 (by decide) u51 g39 (by decide +kernel) (by decide +kernel)
theorem g52 : Good s u52 :=
  Short.verify (d:=stride) hs stream_ok u52 [] (Packet.join (Packet.add 5 g4 (Packet.add 26 g21 (Packet.add 30 g23 (Packet.add 22 g40 (Packet.add 17 g24 (Packet.add 6 g41 (Packet.add 11 g42 (Packet.add 18 g38 (Packet.add 16 g43 (Packet.add 15 g44 (Packet.add 20 g45 (Packet.add 16 g46 (partial_zero s))))))))))))) (Packet.add 18 g47 (Packet.add 2 g25 (Packet.add 19 g48 (Packet.add 11 g49 (Packet.add 21 g39 (Packet.add 22 g50 (Packet.add 5 g51 (partial_zero s))))))))) (by decide +kernel)
theorem g53 : Good s u53 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 40 (by decide) u53 g27 (by decide +kernel) (by decide +kernel)
theorem g54 : Good s u54 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 45 (by decide) u54 g29 (by decide +kernel) (by decide +kernel)
theorem g55 : Good s u55 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 50 (by decide) u55 g30 (by decide +kernel) (by decide +kernel)
theorem g56 : Good s u56 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 40 (by decide) u56 g30 (by decide +kernel) (by decide +kernel)
theorem g57 : Good s u57 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T0 55 (by decide) u57 g32 (by decide +kernel) (by decide +kernel)
theorem g58 : Good s u58 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 0 (by decide) u58 g33 (by decide +kernel) (by decide +kernel)
theorem g59 : Good s u59 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 45 (by decide) u59 g33 (by decide +kernel) (by decide +kernel)
theorem g60 : Good s u60 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 5 (by decide) u60 g34 (by decide +kernel) (by decide +kernel)
theorem g61 : Good s u61 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 50 (by decide) u61 g34 (by decide +kernel) (by decide +kernel)
theorem g62 : Good s u62 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 25 (by decide) u62 g34 (by decide +kernel) (by decide +kernel)
theorem g63 : Good s u63 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 0 (by decide) u63 g31 (by decide +kernel) (by decide +kernel)
noncomputable def grid0 : List ℕ := [rowData0, rowData1, rowData2, rowData3, rowData4, rowData5, rowData6, rowData7, rowData8, rowData9, rowData10, rowData11, rowData12, rowData13, rowData14, rowData15, rowData16, rowData17, rowData18, rowData19, rowData20, rowData21, rowData22, rowData23, rowData24, rowData25, rowData26, rowData27, rowData28, rowData29, rowData30, rowData31, rowData32, rowData33, rowData34, rowData35, rowData36, rowData37, rowData38, rowData39, rowData40, rowData41, rowData42, rowData43, rowData44, rowData45, rowData46, rowData47, rowData48, rowData49, rowData50, rowData51, rowData52, rowData53, rowData54, rowData55, rowData56, rowData57, rowData58, rowData59, rowData60, rowData61, rowData62, rowData63]
noncomputable def bundle0 : Short.Bucket s stream stride :=
  ⟨grid0,by decide +kernel,directPush (x:=rowData0) (by decide +kernel) g0 (directPush (x:=rowData1) (by decide +kernel) g1 (directPush (x:=rowData2) (by decide +kernel) g2 (directPush (x:=rowData3) (by decide +kernel) g3 (directPush (x:=rowData4) (by decide +kernel) g4 (directPush (x:=rowData5) (by decide +kernel) g5 (directPush (x:=rowData6) (by decide +kernel) g6 (directPush (x:=rowData7) (by decide +kernel) g7 (directPush (x:=rowData8) (by decide +kernel) g8 (directPush (x:=rowData9) (by decide +kernel) g9 (directPush (x:=rowData10) (by decide +kernel) g10 (directPush (x:=rowData11) (by decide +kernel) g11 (directPush (x:=rowData12) (by decide +kernel) g12 (directPush (x:=rowData13) (by decide +kernel) g13 (directPush (x:=rowData14) (by decide +kernel) g14 (directPush (x:=rowData15) (by decide +kernel) g15 (directPush (x:=rowData16) (by decide +kernel) g16 (directPush (x:=rowData17) (by decide +kernel) g17 (directPush (x:=rowData18) (by decide +kernel) g18 (directPush (x:=rowData19) (by decide +kernel) g19 (directPush (x:=rowData20) (by decide +kernel) g20 (directPush (x:=rowData21) (by decide +kernel) g21 (directPush (x:=rowData22) (by decide +kernel) g22 (directPush (x:=rowData23) (by decide +kernel) g23 (directPush (x:=rowData24) (by decide +kernel) g24 (directPush (x:=rowData25) (by decide +kernel) g25 (directPush (x:=rowData26) (by decide +kernel) g26 (directPush (x:=rowData27) (by decide +kernel) g27 (directPush (x:=rowData28) (by decide +kernel) g28 (directPush (x:=rowData29) (by decide +kernel) g29 (directPush (x:=rowData30) (by decide +kernel) g30 (directPush (x:=rowData31) (by decide +kernel) g31 (directPush (x:=rowData32) (by decide +kernel) g32 (directPush (x:=rowData33) (by decide +kernel) g33 (directPush (x:=rowData34) (by decide +kernel) g34 (directPush (x:=rowData35) (by decide +kernel) g35 (directPush (x:=rowData36) (by decide +kernel) g36 (directPush (x:=rowData37) (by decide +kernel) g37 (directPush (x:=rowData38) (by decide +kernel) g38 (directPush (x:=rowData39) (by decide +kernel) g39 (directPush (x:=rowData40) (by decide +kernel) g40 (directPush (x:=rowData41) (by decide +kernel) g41 (directPush (x:=rowData42) (by decide +kernel) g42 (directPush (x:=rowData43) (by decide +kernel) g43 (directPush (x:=rowData44) (by decide +kernel) g44 (directPush (x:=rowData45) (by decide +kernel) g45 (directPush (x:=rowData46) (by decide +kernel) g46 (directPush (x:=rowData47) (by decide +kernel) g47 (directPush (x:=rowData48) (by decide +kernel) g48 (directPush (x:=rowData49) (by decide +kernel) g49 (directPush (x:=rowData50) (by decide +kernel) g50 (directPush (x:=rowData51) (by decide +kernel) g51 (directPush (x:=rowData52) (by decide +kernel) g52 (directPush (x:=rowData53) (by decide +kernel) g53 (directPush (x:=rowData54) (by decide +kernel) g54 (directPush (x:=rowData55) (by decide +kernel) g55 (directPush (x:=rowData56) (by decide +kernel) g56 (directPush (x:=rowData57) (by decide +kernel) g57 (directPush (x:=rowData58) (by decide +kernel) g58 (directPush (x:=rowData59) (by decide +kernel) g59 (directPush (x:=rowData60) (by decide +kernel) g60 (directPush (x:=rowData61) (by decide +kernel) g61 (directPush (x:=rowData62) (by decide +kernel) g62 (directPush (x:=rowData63) (by decide +kernel) g63 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g64 : Good s u64 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 10 (by decide) u64 g35 (by decide +kernel) (by decide +kernel)
theorem g65 : Good s u65 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T0 55 (by decide) u65 g35 (by decide +kernel) (by decide +kernel)
theorem g66 : Good s u66 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 30 (by decide) u66 g35 (by decide +kernel) (by decide +kernel)
theorem g67 : Good s u67 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 15 (by decide) u67 g36 (by decide +kernel) (by decide +kernel)
theorem g68 : Good s u68 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 0 (by decide) u68 g36 (by decide +kernel) (by decide +kernel)
theorem g69 : Good s u69 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 35 (by decide) u69 g36 (by decide +kernel) (by decide +kernel)
theorem g70 : Good s u70 :=
  AffineBundle.recover ready fiveMask_ok routeM0D6T0 0 (by decide) u70 g22 (by decide +kernel) (by decide +kernel)
theorem g71 : Good s u71 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 5 (by decide) u71 g37 (by decide +kernel) (by decide +kernel)
theorem g72 : Good s u72 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 40 (by decide) u72 g37 (by decide +kernel) (by decide +kernel)
theorem g73 : Good s u73 :=
  Short.verify (d:=stride) hs stream_ok u73 [(0xd8ae9b873e8df40000000000000000002aa25613790cbd4000064000000000000000030000000000,bundle0)] (Packet.add 18 g64 (Packet.add 4 g65 (Packet.add 12 g66 (Packet.add 3 g67 (Packet.add 15 g68 (Packet.add 11 g69 (Packet.add 4 g70 (Packet.add 14 g71 (Packet.add 29 g72 (partial_zero s)))))))))) (by decide +kernel)
theorem g74 : Good s u74 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 20 (by decide) u74 g40 (by decide +kernel) (by decide +kernel)
theorem g75 : Good s u75 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 25 (by decide) u75 g41 (by decide +kernel) (by decide +kernel)
theorem g76 : Good s u76 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 30 (by decide) u76 g42 (by decide +kernel) (by decide +kernel)
theorem g77 : Good s u77 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 10 (by decide) u77 g42 (by decide +kernel) (by decide +kernel)
theorem g78 : Good s u78 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 45 (by decide) u78 g38 (by decide +kernel) (by decide +kernel)
theorem g79 : Good s u79 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 35 (by decide) u79 g45 (by decide +kernel) (by decide +kernel)
theorem g80 : Good s u80 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 15 (by decide) u80 g45 (by decide +kernel) (by decide +kernel)
theorem g81 : Good s u81 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 5 (by decide) u81 g21 (by decide +kernel) (by decide +kernel)
theorem g82 : Good s u82 :=
  AffineQuick.move hs ready readyGate7 u82 g22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g83 : Good s u83 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 40 (by decide) u83 g46 (by decide +kernel) (by decide +kernel)
theorem g84 : Good s u84 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 20 (by decide) u84 g46 (by decide +kernel) (by decide +kernel)
theorem g85 : Good s u85 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 50 (by decide) u85 g46 (by decide +kernel) (by decide +kernel)
theorem g86 : Good s u86 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 45 (by decide) u86 g47 (by decide +kernel) (by decide +kernel)
theorem g87 : Good s u87 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 25 (by decide) u87 g47 (by decide +kernel) (by decide +kernel)
theorem g88 : Good s u88 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T0 55 (by decide) u88 g47 (by decide +kernel) (by decide +kernel)
theorem g89 : Good s u89 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 30 (by decide) u89 g48 (by decide +kernel) (by decide +kernel)
theorem g90 : Good s u90 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 35 (by decide) u90 g49 (by decide +kernel) (by decide +kernel)
theorem g91 : Good s u91 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 0 (by decide) u91 g49 (by decide +kernel) (by decide +kernel)
theorem g92 : Good s u92 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 5 (by decide) u92 g25 (by decide +kernel) (by decide +kernel)
theorem g93 : Good s u93 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 10 (by decide) u93 g25 (by decide +kernel) (by decide +kernel)
theorem g94 : Good s u94 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 40 (by decide) u94 g50 (by decide +kernel) (by decide +kernel)
theorem g95 : Good s u95 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 45 (by decide) u95 g51 (by decide +kernel) (by decide +kernel)
theorem g96 : Good s u96 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 5 (by decide) u96 g51 (by decide +kernel) (by decide +kernel)
theorem g97 : Good s u97 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 10 (by decide) u97 g39 (by decide +kernel) (by decide +kernel)
theorem g98 : Good s u98 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 15 (by decide) u98 g39 (by decide +kernel) (by decide +kernel)
theorem g99 : Good s u99 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 10 (by decide) u99 g39 (by decide +kernel) (by decide +kernel)
theorem g100 : Good s u100 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 10 (by decide) u100 g52 (by decide +kernel) (by decide +kernel)
theorem g101 : Good s u101 :=
  Short.verify (d:=stride) hs stream_ok u101 [(0x15ea931bd5f795cc6c140000000000000028f8824000000000000000005c0000000,bundle0)] (Packet.join (Packet.add 23 g74 (Packet.add 8 g75 (Packet.add 14 g76 (Packet.add 26 g77 (Packet.add 9 g78 (Packet.add 10 g79 (Packet.add 21 g80 (Packet.add 30 g81 (Packet.add 1 g82 (Packet.add 29 g83 (Packet.add 3 g84 (Packet.add 25 g85 (partial_zero s))))))))))))) (Packet.join (Packet.add 6 g86 (Packet.add 17 g87 (Packet.add 19 g88 (Packet.add 13 g89 (Packet.add 18 g90 (Packet.add 17 g91 (Packet.add 8 g92 (Packet.add 29 g93 (Packet.add 3 g94 (Packet.add 8 g95 (Packet.add 11 g96 (Packet.add 26 g97 (partial_zero s))))))))))))) (Packet.add 22 g98 (Packet.add 10 g99 (Packet.add 4 g100 (partial_zero s)))))) (by decide +kernel)
theorem g102 : Good s u102 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 50 (by decide) u102 g43 (by decide +kernel) (by decide +kernel)
theorem g103 : Good s u103 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T1 55 (by decide) u103 g44 (by decide +kernel) (by decide +kernel)
theorem g104 : Good s u104 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 50 (by decide) u104 g44 (by decide +kernel) (by decide +kernel)
theorem g105 : Good s u105 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 15 (by decide) u105 g45 (by decide +kernel) (by decide +kernel)
theorem g106 : Good s u106 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 0 (by decide) u106 g81 (by decide +kernel) (by decide +kernel)
theorem g107 : Good s u107 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T1 55 (by decide) u107 g81 (by decide +kernel) (by decide +kernel)
theorem g108 : Good s u108 :=
  AffineBundle.recover ready fiveMask_ok routeM0D6T0 5 (by decide) u108 g21 (by decide +kernel) (by decide +kernel)
theorem g109 : Good s u109 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 15 (by decide) u109 g25 (by decide +kernel) (by decide +kernel)
theorem g110 : Good s u110 :=
  Short.verify (d:=stride) hs stream_ok u110 [(0x7df4cde1805e0ae1f380000000000000007d203a00000000000000006800000000,bundle0)] (Packet.join (Packet.add 18 g74 (Packet.add 1 g75 (Packet.add 27 g76 (Packet.add 9 g77 (Packet.add 4 g102 (Packet.add 27 g103 (Packet.add 24 g104 (Packet.add 18 g78 (Packet.add 21 g80 (Packet.add 8 g105 (Packet.add 30 g81 (Packet.add 18 g106 (partial_zero s))))))))))))) (Packet.join (Packet.add 13 g107 (Packet.add 21 g108 (Packet.add 18 g82 (Packet.add 4 g83 (Packet.add 25 g84 (Packet.add 6 g85 (Packet.add 17 g86 (Packet.add 24 g87 (Packet.add 16 g88 (Packet.add 2 g89 (Packet.add 11 g90 (Packet.add 27 g91 (partial_zero s))))))))))))) (Packet.add 21 g92 (Packet.add 10 g93 (Packet.add 15 g109 (Packet.add 4 g94 (Packet.add 20 g95 (Packet.add 12 g96 (Packet.add 14 g97 (Packet.add 24 g98 (Packet.add 24 g99 (Packet.add 10 g100 (Packet.add 14 g101 (partial_zero s)))))))))))))) (by decide +kernel)
theorem g111 : Good s u111 :=
  AffineBundle.recover ready fiveMask_ok routeM0D10T0 0 (by decide) u111 g22 (by decide +kernel) (by decide +kernel)
theorem g112 : Good s u112 :=
  Short.verify (d:=stride) hs stream_ok u112 [(0x5000000000000000031181a00000000000000000000000000,bundle0)] (Packet.add 28 g111 (partial_zero s)) (by decide +kernel)
theorem g113 : Good s u113 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 20 (by decide) u113 g112 (by decide +kernel) (by decide +kernel)
theorem g114 : Good s u114 :=
  Short.verify (d:=stride) hs stream_ok u114 [(0x1900000000000000000000000000000000000000000000000000000000000000000,bundle0)] (Packet.add 18 g112 (Packet.add 6 g113 (partial_zero s))) (by decide +kernel)
theorem g115 : Good s u115 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 0 (by decide) u115 g112 (by decide +kernel) (by decide +kernel)
theorem g116 : Good s u116 :=
  Short.verify (d:=stride) hs stream_ok u116 [(0x902a0000000000050000000000000000000000000000000000000000000000000,bundle0)] (Packet.add 11 g112 (Packet.add 10 g115 (Packet.add 15 g113 (Packet.add 13 g114 (partial_zero s))))) (by decide +kernel)
theorem g117 : Good s u117 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 5 (by decide) u117 g112 (by decide +kernel) (by decide +kernel)
theorem g118 : Good s u118 :=
  Short.verify (d:=stride) hs stream_ok u118 [(0x102c03380a000009ec000000000000002a0003000000000000000000000000000,bundle0)] (Packet.add 11 g112 (Packet.add 21 g117 (Packet.add 12 g113 (Packet.add 29 g114 (Packet.add 12 g116 (partial_zero s)))))) (by decide +kernel)
theorem g119 : Good s u119 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 15 (by decide) u119 g21 (by decide +kernel) (by decide +kernel)
theorem g120 : Good s u120 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 10 (by decide) u120 g39 (by decide +kernel) (by decide +kernel)
theorem g121 : Good s u121 :=
  Short.verify (d:=stride) hs stream_ok u121 [(0xb18acc40200000a880000000000000005a000200000000000000000000000000,bundle0)] (Packet.add 25 g119 (Packet.add 21 g120 (Packet.add 14 g112 (Packet.add 6 g113 (Packet.add 30 g114 (Packet.add 28 g116 (Packet.add 6 g118 (partial_zero s)))))))) (by decide +kernel)
theorem g122 : Good s u122 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 15 (by decide) u122 g25 (by decide +kernel) (by decide +kernel)
theorem g123 : Good s u123 :=
  Short.verify (d:=stride) hs stream_ok u123 [(0xd09903480001000460000000000000002a0000a00000000000000000000000000,bundle0)] (Packet.add 27 g122 (Packet.add 27 g112 (Packet.add 1 g113 (Packet.add 5 g114 (Packet.add 22 g116 (Packet.add 30 g118 (Packet.add 8 g121 (partial_zero s)))))))) (by decide +kernel)
theorem g124 : Good s u124 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 20 (by decide) u124 g112 (by decide +kernel) (by decide +kernel)
theorem g125 : Good s u125 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 20 (by decide) u125 g112 (by decide +kernel) (by decide +kernel)
theorem g126 : Good s u126 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 25 (by decide) u126 g116 (by decide +kernel) (by decide +kernel)
theorem g127 : Good s u127 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 30 (by decide) u127 g118 (by decide +kernel) (by decide +kernel)
noncomputable def grid1 : List ℕ := [rowData64, rowData65, rowData66, rowData67, rowData68, rowData69, rowData70, rowData71, rowData72, rowData73, rowData74, rowData75, rowData76, rowData77, rowData78, rowData79, rowData80, rowData81, rowData82, rowData83, rowData84, rowData85, rowData86, rowData87, rowData88, rowData89, rowData90, rowData91, rowData92, rowData93, rowData94, rowData95, rowData96, rowData97, rowData98, rowData99, rowData100, rowData101, rowData102, rowData103, rowData104, rowData105, rowData106, rowData107, rowData108, rowData109, rowData110, rowData111, rowData112, rowData113, rowData114, rowData115, rowData116, rowData117, rowData118, rowData119, rowData120, rowData121, rowData122, rowData123, rowData124, rowData125, rowData126, rowData127]
noncomputable def bundle1 : Short.Bucket s stream stride :=
  ⟨grid1,by decide +kernel,directPush (x:=rowData64) (by decide +kernel) g64 (directPush (x:=rowData65) (by decide +kernel) g65 (directPush (x:=rowData66) (by decide +kernel) g66 (directPush (x:=rowData67) (by decide +kernel) g67 (directPush (x:=rowData68) (by decide +kernel) g68 (directPush (x:=rowData69) (by decide +kernel) g69 (directPush (x:=rowData70) (by decide +kernel) g70 (directPush (x:=rowData71) (by decide +kernel) g71 (directPush (x:=rowData72) (by decide +kernel) g72 (directPush (x:=rowData73) (by decide +kernel) g73 (directPush (x:=rowData74) (by decide +kernel) g74 (directPush (x:=rowData75) (by decide +kernel) g75 (directPush (x:=rowData76) (by decide +kernel) g76 (directPush (x:=rowData77) (by decide +kernel) g77 (directPush (x:=rowData78) (by decide +kernel) g78 (directPush (x:=rowData79) (by decide +kernel) g79 (directPush (x:=rowData80) (by decide +kernel) g80 (directPush (x:=rowData81) (by decide +kernel) g81 (directPush (x:=rowData82) (by decide +kernel) g82 (directPush (x:=rowData83) (by decide +kernel) g83 (directPush (x:=rowData84) (by decide +kernel) g84 (directPush (x:=rowData85) (by decide +kernel) g85 (directPush (x:=rowData86) (by decide +kernel) g86 (directPush (x:=rowData87) (by decide +kernel) g87 (directPush (x:=rowData88) (by decide +kernel) g88 (directPush (x:=rowData89) (by decide +kernel) g89 (directPush (x:=rowData90) (by decide +kernel) g90 (directPush (x:=rowData91) (by decide +kernel) g91 (directPush (x:=rowData92) (by decide +kernel) g92 (directPush (x:=rowData93) (by decide +kernel) g93 (directPush (x:=rowData94) (by decide +kernel) g94 (directPush (x:=rowData95) (by decide +kernel) g95 (directPush (x:=rowData96) (by decide +kernel) g96 (directPush (x:=rowData97) (by decide +kernel) g97 (directPush (x:=rowData98) (by decide +kernel) g98 (directPush (x:=rowData99) (by decide +kernel) g99 (directPush (x:=rowData100) (by decide +kernel) g100 (directPush (x:=rowData101) (by decide +kernel) g101 (directPush (x:=rowData102) (by decide +kernel) g102 (directPush (x:=rowData103) (by decide +kernel) g103 (directPush (x:=rowData104) (by decide +kernel) g104 (directPush (x:=rowData105) (by decide +kernel) g105 (directPush (x:=rowData106) (by decide +kernel) g106 (directPush (x:=rowData107) (by decide +kernel) g107 (directPush (x:=rowData108) (by decide +kernel) g108 (directPush (x:=rowData109) (by decide +kernel) g109 (directPush (x:=rowData110) (by decide +kernel) g110 (directPush (x:=rowData111) (by decide +kernel) g111 (directPush (x:=rowData112) (by decide +kernel) g112 (directPush (x:=rowData113) (by decide +kernel) g113 (directPush (x:=rowData114) (by decide +kernel) g114 (directPush (x:=rowData115) (by decide +kernel) g115 (directPush (x:=rowData116) (by decide +kernel) g116 (directPush (x:=rowData117) (by decide +kernel) g117 (directPush (x:=rowData118) (by decide +kernel) g118 (directPush (x:=rowData119) (by decide +kernel) g119 (directPush (x:=rowData120) (by decide +kernel) g120 (directPush (x:=rowData121) (by decide +kernel) g121 (directPush (x:=rowData122) (by decide +kernel) g122 (directPush (x:=rowData123) (by decide +kernel) g123 (directPush (x:=rowData124) (by decide +kernel) g124 (directPush (x:=rowData125) (by decide +kernel) g125 (directPush (x:=rowData126) (by decide +kernel) g126 (directPush (x:=rowData127) (by decide +kernel) g127 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g128 : Good s u128 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 35 (by decide) u128 g121 (by decide +kernel) (by decide +kernel)
theorem g129 : Good s u129 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 5 (by decide) u129 g123 (by decide +kernel) (by decide +kernel)
theorem g130 : Good s u130 :=
  Short.verify (d:=stride) hs stream_ok u130 [(0x980000000000000e00000000000000003a0000000000000000000000000000000,bundle0), (0xa682de01c000819050c0001800000000000755e00002600000000000000000000000000000000000,bundle1)] (Packet.add 16 g128 (Packet.add 5 g129 (partial_zero s))) (by decide +kernel)
theorem g131 : Good s u131 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 10 (by decide) u131 g119 (by decide +kernel) (by decide +kernel)
theorem g132 : Good s u132 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 40 (by decide) u132 g119 (by decide +kernel) (by decide +kernel)
theorem g133 : Good s u133 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 20 (by decide) u133 g112 (by decide +kernel) (by decide +kernel)
theorem g134 : Good s u134 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 20 (by decide) u134 g123 (by decide +kernel) (by decide +kernel)
theorem g135 : Good s u135 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 45 (by decide) u135 g123 (by decide +kernel) (by decide +kernel)
theorem g136 : Good s u136 :=
  Short.verify (d:=stride) hs stream_ok u136 [(0xd0020df000000002740000000000000027a000c00000000000000000000000000,bundle0), (0x34f57030070816020e400000f000000000d28c0002140000ed80600001202400000000000000000,bundle1)] (Packet.add 15 g131 (Packet.add 10 g132 (Packet.add 23 g133 (Packet.add 28 g128 (Packet.add 28 g134 (Packet.add 3 g135 (Packet.add 15 g130 (partial_zero s)))))))) (by decide +kernel)
theorem g137 : Good s u137 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 15 (by decide) u137 g118 (by decide +kernel) (by decide +kernel)
theorem g138 : Good s u138 :=
  Short.verify (d:=stride) hs stream_ok u138 [(0x700000000000000900000000000000000c0000000000000000000000000000000,bundle0), (0x390de382e00401e066ea01060000000000091580001f200000000000000000000000000000000000,bundle1)] (Packet.add 19 g133 (Packet.add 27 g137 (Packet.add 10 g128 (Packet.add 3 g135 (Packet.add 30 g130 (Packet.add 30 g136 (partial_zero s))))))) (by decide +kernel)
theorem g139 : Good s u139 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 25 (by decide) u139 g121 (by decide +kernel) (by decide +kernel)
theorem g140 : Good s u140 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 20 (by decide) u140 g121 (by decide +kernel) (by decide +kernel)
theorem g141 : Good s u141 :=
  Short.verify (d:=stride) hs stream_ok u141 [(0x882e0e840000000124000000000000002bd000800000000000000000000000000,bundle0), (0x1ea52a00c089819003cf003a0700000000078a600035e0001e482e00001703000000000000000000,bundle1)] (Packet.add 25 g131 (Packet.add 12 g133 (Packet.add 27 g137 (Packet.add 4 g139 (Packet.add 3 g140 (Packet.add 24 g128 (Packet.add 27 g135 (Packet.add 29 g130 (Packet.add 9 g136 (Packet.add 1 g138 (partial_zero s))))))))))) (by decide +kernel)
theorem g142 : Good s u142 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 25 (by decide) u142 g116 (by decide +kernel) (by decide +kernel)
theorem g143 : Good s u143 :=
  Short.verify (d:=stride) hs stream_ok u143 [(0x12056800000009c40000000000000034a001600000000000000000000000000,bundle0), (0x6ea64582e0464170063a00120b800000240e5ca00000100005881200000900800000000000000000,bundle1)] (Packet.add 30 g131 (Packet.add 12 g133 (Packet.add 13 g142 (Packet.add 11 g139 (Packet.add 7 g140 (Packet.add 24 g128 (Packet.add 4 g135 (Packet.add 12 g130 (Packet.add 1 g136 (Packet.add 18 g138 (Packet.add 5 g141 (partial_zero s)))))))))))) (by decide +kernel)
theorem g144 : Good s u144 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 30 (by decide) u144 g118 (by decide +kernel) (by decide +kernel)
theorem g145 : Good s u145 :=
  Short.verify (d:=stride) hs stream_ok u145 [(0xe8020e400000000a500000000000000025c003200000000000000000000000000,bundle0), (0xc8344e03805cc16045ad001204800000000cac000035200001500a00000901000000000000000000,bundle1)] (Packet.join (Packet.add 22 g131 (Packet.add 7 g132 (Packet.add 22 g133 (Packet.add 1 g142 (Packet.add 30 g144 (Packet.add 9 g139 (Packet.add 27 g140 (Packet.add 8 g128 (Packet.add 11 g135 (Packet.add 27 g130 (Packet.add 29 g136 (Packet.add 22 g138 (partial_zero s))))))))))))) (Packet.add 4 g141 (Packet.add 15 g143 (partial_zero s)))) (by decide +kernel)
theorem g146 : Good s u146 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 35 (by decide) u146 g116 (by decide +kernel) (by decide +kernel)
theorem g147 : Good s u147 :=
  Short.verify (d:=stride) hs stream_ok u147 [(0xe0260af00000000b0800000000000000314002c00000000000000000000000000,bundle0), (0x4a4c3902c030804005630008048000000000efa00005c0001be81130000d04800000000000000000,bundle1)] (Packet.join (Packet.add 25 g131 (Packet.add 17 g133 (Packet.add 12 g146 (Packet.add 24 g142 (Packet.add 7 g139 (Packet.add 18 g140 (Packet.add 10 g128 (Packet.add 16 g135 (Packet.add 20 g130 (Packet.add 21 g138 (Packet.add 24 g141 (Packet.add 23 g143 (partial_zero s))))))))))))) (Packet.add 3 g145 (partial_zero s))) (by decide +kernel)
theorem g148 : Good s u148 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 30 (by decide) u148 g78 (by decide +kernel) (by decide +kernel)
theorem g149 : Good s u149 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 50 (by decide) u149 g78 (by decide +kernel) (by decide +kernel)
theorem g150 : Good s u150 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T1 55 (by decide) u150 g81 (by decide +kernel) (by decide +kernel)
theorem g151 : Good s u151 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 40 (by decide) u151 g48 (by decide +kernel) (by decide +kernel)
theorem g152 : Good s u152 :=
  AffineBundle.recover ready fiveMask_ok routeM0D10T0 5 (by decide) u152 g37 (by decide +kernel) (by decide +kernel)
theorem g153 : Good s u153 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 0 (by decide) u153 g113 (by decide +kernel) (by decide +kernel)
theorem g154 : Good s u154 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 5 (by decide) u154 g114 (by decide +kernel) (by decide +kernel)
theorem g155 : Good s u155 :=
  Short.verify (d:=stride) hs stream_ok u155 [(0x1326fd4814024007bc000000000000002e4003600000000000000000000000000,bundle0), (0xd36efb0040da80302796003206001500000cf338ec565a6f8de0161003bb01400000000000000000,bundle1)] (Packet.join (Packet.add 5 g148 (Packet.add 7 g149 (Packet.add 16 g131 (Packet.add 6 g132 (Packet.add 14 g150 (Packet.add 17 g151 (Packet.add 14 g152 (Packet.add 15 g153 (Packet.add 14 g133 (Packet.add 7 g154 (Packet.add 29 g142 (Packet.add 10 g139 (partial_zero s))))))))))))) (Packet.add 16 g140 (Packet.add 27 g128 (Packet.add 6 g135 (Packet.add 14 g136 (Packet.add 22 g138 (Packet.add 19 g141 (Packet.add 1 g143 (Packet.add 17 g145 (Packet.add 16 g147 (partial_zero s))))))))))) (by decide +kernel)
theorem g156 : Good s u156 :=
  AffineBundle.recover ready fiveMask_ok routeM0D6T0 10 (by decide) u156 g25 (by decide +kernel) (by decide +kernel)
theorem g157 : Good s u157 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 10 (by decide) u157 g97 (by decide +kernel) (by decide +kernel)
theorem g158 : Good s u158 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 15 (by decide) u158 g98 (by decide +kernel) (by decide +kernel)
theorem g159 : Good s u159 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 20 (by decide) u159 g99 (by decide +kernel) (by decide +kernel)
theorem g160 : Good s u160 :=
  AffineBundle.recover ready fiveMask_ok routeM0D6T0 15 (by decide) u160 g39 (by decide +kernel) (by decide +kernel)
theorem g161 : Good s u161 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 25 (by decide) u161 g124 (by decide +kernel) (by decide +kernel)
theorem g162 : Good s u162 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 30 (by decide) u162 g133 (by decide +kernel) (by decide +kernel)
theorem g163 : Good s u163 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 35 (by decide) u163 g125 (by decide +kernel) (by decide +kernel)
theorem g164 : Good s u164 :=
  AffineBundle.recover ready fiveMask_ok routeM0D6T0 20 (by decide) u164 g112 (by decide +kernel) (by decide +kernel)
theorem g165 : Good s u165 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 25 (by decide) u165 g114 (by decide +kernel) (by decide +kernel)
theorem g166 : Good s u166 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 25 (by decide) u166 g114 (by decide +kernel) (by decide +kernel)
theorem g167 : Good s u167 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 25 (by decide) u167 g114 (by decide +kernel) (by decide +kernel)
theorem g168 : Good s u168 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 30 (by decide) u168 g116 (by decide +kernel) (by decide +kernel)
theorem g169 : Good s u169 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 30 (by decide) u169 g116 (by decide +kernel) (by decide +kernel)
theorem g170 : Good s u170 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 30 (by decide) u170 g116 (by decide +kernel) (by decide +kernel)
theorem g171 : Good s u171 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 35 (by decide) u171 g118 (by decide +kernel) (by decide +kernel)
theorem g172 : Good s u172 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 35 (by decide) u172 g118 (by decide +kernel) (by decide +kernel)
theorem g173 : Good s u173 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 35 (by decide) u173 g118 (by decide +kernel) (by decide +kernel)
theorem g174 : Good s u174 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 40 (by decide) u174 g121 (by decide +kernel) (by decide +kernel)
theorem g175 : Good s u175 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 40 (by decide) u175 g121 (by decide +kernel) (by decide +kernel)
theorem g176 : Good s u176 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 40 (by decide) u176 g121 (by decide +kernel) (by decide +kernel)
theorem g177 : Good s u177 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 45 (by decide) u177 g123 (by decide +kernel) (by decide +kernel)
theorem g178 : Good s u178 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 45 (by decide) u178 g123 (by decide +kernel) (by decide +kernel)
theorem g179 : Good s u179 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 45 (by decide) u179 g123 (by decide +kernel) (by decide +kernel)
theorem g180 : Good s u180 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 40 (by decide) u180 g143 (by decide +kernel) (by decide +kernel)
theorem g181 : Good s u181 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 45 (by decide) u181 g145 (by decide +kernel) (by decide +kernel)
theorem g182 : Good s u182 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 50 (by decide) u182 g147 (by decide +kernel) (by decide +kernel)
theorem g183 : Good s u183 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 35 (by decide) u183 g155 (by decide +kernel) (by decide +kernel)
theorem g184 : Good s u184 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T2 55 (by decide) u184 g155 (by decide +kernel) (by decide +kernel)
theorem g185 : Good s u185 :=
  Short.verify (d:=stride) hs stream_ok u185 [(0xe80000000000000e80000000000000000a0000000000000000000000000000000,bundle0), (0x88d6f280800281b06fce00060000000000097000001f900000000000000000000000000000000000,bundle1)] (Packet.join (Packet.join (Packet.add 5 g156 (Packet.add 8 g157 (Packet.add 10 g158 (Packet.add 29 g159 (Packet.add 22 g160 (Packet.add 11 g153 (Packet.add 1 g161 (Packet.add 2 g133 (Packet.add 29 g162 (Packet.add 19 g163 (Packet.add 4 g164 (Packet.add 3 g154 (partial_zero s))))))))))))) (Packet.add 5 g165 (Packet.add 30 g166 (Packet.add 2 g167 (Packet.add 25 g168 (Packet.add 12 g169 (Packet.add 3 g170 (Packet.add 5 g171 (Packet.add 8 g172 (Packet.add 15 g173 (Packet.add 6 g128 (Packet.add 8 g174 (Packet.add 7 g175 (partial_zero s)))))))))))))) (Packet.join (Packet.add 19 g176 (Packet.add 24 g135 (Packet.add 4 g177 (Packet.add 8 g178 (Packet.add 17 g179 (Packet.add 12 g130 (Packet.add 28 g136 (Packet.add 13 g138 (Packet.add 30 g141 (Packet.add 8 g143 (Packet.add 15 g180 (Packet.add 21 g145 (partial_zero s))))))))))))) (Packet.add 15 g181 (Packet.add 18 g147 (Packet.add 21 g182 (Packet.add 26 g155 (Packet.add 16 g183 (Packet.add 19 g184 (partial_zero s))))))))) (by decide +kernel)
theorem g186 : Good s u186 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 0 (by decide) u186 g132 (by decide +kernel) (by decide +kernel)
theorem g187 : Good s u187 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 50 (by decide) u187 g119 (by decide +kernel) (by decide +kernel)
theorem g188 : Good s u188 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T0 55 (by decide) u188 g45 (by decide +kernel) (by decide +kernel)
theorem g189 : Good s u189 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 50 (by decide) u189 g45 (by decide +kernel) (by decide +kernel)
theorem g190 : Good s u190 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T1 0 (by decide) u190 g81 (by decide +kernel) (by decide +kernel)
theorem g191 : Good s u191 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 40 (by decide) u191 g108 (by decide +kernel) (by decide +kernel)
noncomputable def grid2 : List ℕ := [rowData128, rowData129, rowData130, rowData131, rowData132, rowData133, rowData134, rowData135, rowData136, rowData137, rowData138, rowData139, rowData140, rowData141, rowData142, rowData143, rowData144, rowData145, rowData146, rowData147, rowData148, rowData149, rowData150, rowData151, rowData152, rowData153, rowData154, rowData155, rowData156, rowData157, rowData158, rowData159, rowData160, rowData161, rowData162, rowData163, rowData164, rowData165, rowData166, rowData167, rowData168, rowData169, rowData170, rowData171, rowData172, rowData173, rowData174, rowData175, rowData176, rowData177, rowData178, rowData179, rowData180, rowData181, rowData182, rowData183, rowData184, rowData185, rowData186, rowData187, rowData188, rowData189, rowData190, rowData191]
noncomputable def bundle2 : Short.Bucket s stream stride :=
  ⟨grid2,by decide +kernel,directPush (x:=rowData128) (by decide +kernel) g128 (directPush (x:=rowData129) (by decide +kernel) g129 (directPush (x:=rowData130) (by decide +kernel) g130 (directPush (x:=rowData131) (by decide +kernel) g131 (directPush (x:=rowData132) (by decide +kernel) g132 (directPush (x:=rowData133) (by decide +kernel) g133 (directPush (x:=rowData134) (by decide +kernel) g134 (directPush (x:=rowData135) (by decide +kernel) g135 (directPush (x:=rowData136) (by decide +kernel) g136 (directPush (x:=rowData137) (by decide +kernel) g137 (directPush (x:=rowData138) (by decide +kernel) g138 (directPush (x:=rowData139) (by decide +kernel) g139 (directPush (x:=rowData140) (by decide +kernel) g140 (directPush (x:=rowData141) (by decide +kernel) g141 (directPush (x:=rowData142) (by decide +kernel) g142 (directPush (x:=rowData143) (by decide +kernel) g143 (directPush (x:=rowData144) (by decide +kernel) g144 (directPush (x:=rowData145) (by decide +kernel) g145 (directPush (x:=rowData146) (by decide +kernel) g146 (directPush (x:=rowData147) (by decide +kernel) g147 (directPush (x:=rowData148) (by decide +kernel) g148 (directPush (x:=rowData149) (by decide +kernel) g149 (directPush (x:=rowData150) (by decide +kernel) g150 (directPush (x:=rowData151) (by decide +kernel) g151 (directPush (x:=rowData152) (by decide +kernel) g152 (directPush (x:=rowData153) (by decide +kernel) g153 (directPush (x:=rowData154) (by decide +kernel) g154 (directPush (x:=rowData155) (by decide +kernel) g155 (directPush (x:=rowData156) (by decide +kernel) g156 (directPush (x:=rowData157) (by decide +kernel) g157 (directPush (x:=rowData158) (by decide +kernel) g158 (directPush (x:=rowData159) (by decide +kernel) g159 (directPush (x:=rowData160) (by decide +kernel) g160 (directPush (x:=rowData161) (by decide +kernel) g161 (directPush (x:=rowData162) (by decide +kernel) g162 (directPush (x:=rowData163) (by decide +kernel) g163 (directPush (x:=rowData164) (by decide +kernel) g164 (directPush (x:=rowData165) (by decide +kernel) g165 (directPush (x:=rowData166) (by decide +kernel) g166 (directPush (x:=rowData167) (by decide +kernel) g167 (directPush (x:=rowData168) (by decide +kernel) g168 (directPush (x:=rowData169) (by decide +kernel) g169 (directPush (x:=rowData170) (by decide +kernel) g170 (directPush (x:=rowData171) (by decide +kernel) g171 (directPush (x:=rowData172) (by decide +kernel) g172 (directPush (x:=rowData173) (by decide +kernel) g173 (directPush (x:=rowData174) (by decide +kernel) g174 (directPush (x:=rowData175) (by decide +kernel) g175 (directPush (x:=rowData176) (by decide +kernel) g176 (directPush (x:=rowData177) (by decide +kernel) g177 (directPush (x:=rowData178) (by decide +kernel) g178 (directPush (x:=rowData179) (by decide +kernel) g179 (directPush (x:=rowData180) (by decide +kernel) g180 (directPush (x:=rowData181) (by decide +kernel) g181 (directPush (x:=rowData182) (by decide +kernel) g182 (directPush (x:=rowData183) (by decide +kernel) g183 (directPush (x:=rowData184) (by decide +kernel) g184 (directPush (x:=rowData185) (by decide +kernel) g185 (directPush (x:=rowData186) (by decide +kernel) g186 (directPush (x:=rowData187) (by decide +kernel) g187 (directPush (x:=rowData188) (by decide +kernel) g188 (directPush (x:=rowData189) (by decide +kernel) g189 (directPush (x:=rowData190) (by decide +kernel) g190 (directPush (x:=rowData191) (by decide +kernel) g191 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g192 : Good s u192 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 45 (by decide) u192 g82 (by decide +kernel) (by decide +kernel)
theorem g193 : Good s u193 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 5 (by decide) u193 g82 (by decide +kernel) (by decide +kernel)
theorem g194 : Good s u194 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T1 5 (by decide) u194 g46 (by decide +kernel) (by decide +kernel)
theorem g195 : Good s u195 :=
  AffineBundle.recover ready fiveMask_ok routeM0D4T0 55 (by decide) u195 g46 (by decide +kernel) (by decide +kernel)
theorem g196 : Good s u196 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 50 (by decide) u196 g46 (by decide +kernel) (by decide +kernel)
theorem g197 : Good s u197 :=
  AffineBundle.recover ready fiveMask_ok routeM0D1T2 50 (by decide) u197 g88 (by decide +kernel) (by decide +kernel)
theorem g198 : Good s u198 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 10 (by decide) u198 g88 (by decide +kernel) (by decide +kernel)
theorem g199 : Good s u199 :=
  AffineBundle.recover ready fiveMask_ok routeM0D3T1 10 (by decide) u199 g47 (by decide +kernel) (by decide +kernel)
theorem g200 : Good s u200 :=
  AffineQuick.move hs ready readyGate4 u200 g47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g201 : Good s u201 :=
  AffineBundle.recover ready fiveMask_ok routeM0D5T0 55 (by decide) u201 g47 (by decide +kernel) (by decide +kernel)
theorem g202 : Good s u202 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 15 (by decide) u202 g92 (by decide +kernel) (by decide +kernel)
theorem g203 : Good s u203 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 20 (by decide) u203 g93 (by decide +kernel) (by decide +kernel)
theorem g204 : Good s u204 :=
  AffineBundle.recover ready fiveMask_ok routeM0D2T3 25 (by decide) u204 g109 (by decide +kernel) (by decide +kernel)
theorem g205 : Good s u205 :=
  AffineBundle.recover ready fiveMask_ok routeM0D0T2 45 (by decide) u205 g155 (by decide +kernel) (by decide +kernel)
theorem g206 : Good s u206 :=
  Short.verify (d:=stride) hs stream_ok u206 [(0x581a0f02e0000009240000000000000006e001800000000000000000000000000,bundle0), (0x447d1b80008481d05c7000020d834000000bd880000ac0000d900000248b01800000000000000000,bundle1), (0x7456cb2d5b64500deea95719cf09c52a5d522eea59e424ca60040c0900c0c010007404e81ad42c05,bundle2)] (Packet.join (Packet.add 22 g192 (Packet.add 30 g193 (Packet.add 25 g194 (Packet.add 24 g195 (Packet.add 9 g196 (Packet.add 11 g197 (Packet.add 19 g198 (Packet.add 26 g199 (Packet.add 24 g200 (Packet.add 16 g201 (Packet.add 10 g202 (Packet.add 28 g203 (partial_zero s))))))))))))) (Packet.add 13 g204 (Packet.add 20 g205 (partial_zero s)))) (by decide +kernel)
noncomputable def rowData207 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u207 : ℕ := Short.expand stream stride rowData207
noncomputable def rowData208 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u208 : ℕ := Short.expand stream stride rowData208
noncomputable def rowData209 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u209 : ℕ := Short.expand stream stride rowData209
noncomputable def rowData210 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x2a0f6da0000008e0000000000000000a9002400000000000000000000000000,0), (0xd745e1030084c0b0042000300980c000000603200017700017280000706302800000000000000000,1), (0xc445272151d51200182ee4e76909e2f25c059e373ef9c88ca003cc0b02c0880200240d08295da811,2), (0x31269015b923064591c26b6,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u210 : ℕ := Short.expand stream stride rowData210
noncomputable def rowData211 : ℕ := by
  run_tac
    let v := proposeShift gatePath9 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u211 : ℕ := Short.expand stream stride rowData211
noncomputable def rowData212 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u212 : ℕ := Short.expand stream stride rowData212
noncomputable def rowData213 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x10000000000000020000000000000000120000000000000000000000000000000,0), (0x3ef4dc83200080d05b1200200000000000035f200015200000000000000000000000000000000000,1), (0x13c5db0090cc8018711a4a5ea6362c5c33216a2efa00000020160983a005c1c102a00301d,2), (0x1f1d4000000000000000000000,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u213 : ℕ := Short.expand stream stride rowData213
noncomputable def rowData214 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u214 : ℕ := Short.expand stream stride rowData214
noncomputable def rowData215 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x601a01c58000000cbc0000000000000009e003200000000000000000000000000,0), (0x7525db81a01141a005aa00240a0300000000a9600038700008680000580903c00000000000000000,1), (0x30d8335f05f06c051fd738da23ed316a6b90d153d62d41f22004a8080240502e002c027831c6c018,2), (0x598905ca080801bd0f084b637cc3b,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u215 : ℕ := Short.expand stream stride rowData215
noncomputable def rowData216 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 87)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u216 : ℕ := Short.expand stream stride rowData216
noncomputable def rowData217 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u217 : ℕ := Short.expand stream stride rowData217
noncomputable def rowData218 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x80240eb6e0000006440000000000000031d002400000000000000000000000000,0), (0x7d974383403ec1e0048f000c0701800000031880003b30000fa000006b9e07800000000000000000,1), (0x44eef83da2849a007425d2940f11c82b344ee26b51014d66a0036001826018140024085832181000,2), (0x307681a0d7260f6015a6eaacc61a29884,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u218 : ℕ := Short.expand stream stride rowData218
noncomputable def rowData219 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 136)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u219 : ℕ := Short.expand stream stride rowData219
noncomputable def rowData220 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u220 : ℕ := Short.expand stream stride rowData220
noncomputable def rowData221 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u221 : ℕ := Short.expand stream stride rowData221
noncomputable def rowData222 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u222 : ℕ := Short.expand stream stride rowData222
noncomputable def rowData223 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xe0000000000000090000000000000000260000000000000000000000000000000,0), (0x5ecb85016004418046a2002c00000000000a0c000018300000000000000000000000000000000000,1), (0x285d47408a618c03ad0b5a227b07ca0a3f5b51eec6000000d8040083a00701ad80e00181d,2), (0x26a856c001024084d6093c00000000000000000,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u223 : ℕ := Short.expand stream stride rowData223
noncomputable def rowData224 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 130)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u224 : ℕ := Short.expand stream stride rowData224
noncomputable def rowData225 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u225 : ℕ := Short.expand stream stride rowData225
noncomputable def rowData226 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xc8000000000000030000000000000000020000000000000000000000000000000,0), (0xac869081c00380e062e60002000000000005be200008600000000000000000000000000000000000,1), (0x242d65807be2bd640d6e020e6b118e3a44101aac8e000000682c04830006008c01c000415,2), (0x24dbc80a47400283a0216a014400000000000000000,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u226 : ℕ := Short.expand stream stride rowData226
noncomputable def rowData227 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u227 : ℕ := Short.expand stream stride rowData227
noncomputable def rowData228 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x201802f8400000091400000000000000193001c00000000000000000000000000,0), (0x98cd72022085812064b3001e0e0220000006dfa0001590001ce80000339d04000000000000000000,1), (0xcc2bd4b27424020702f5876ab9d2c968e334977489b4a12ee001a6070360e03c005419100193f81e,2), (0x462e025c11e840c40240e5460db00b867bbcaaf45f933,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u228 : ℕ := Short.expand stream stride rowData228
noncomputable def rowData229 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 135)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u229 : ℕ := Short.expand stream stride rowData229
noncomputable def rowData230 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u230 : ℕ := Short.expand stream stride rowData230
noncomputable def rowData231 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x4062500000003ec000000000000001a5000200000000000000000000000000,0), (0xaadde40180f341105d7c00380201e000000677a0002e60000960000006d406c00000000000000000,1), (0xeef3d4b9af615a09811811ab2b06c6720c23b8249b087cbc4000560a8140a82c00541c503101940a,2), (0x2e9802817994039381ea82c0edf80bf81957b8333b42ed31e,3)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u231 : ℕ := Short.expand stream stride rowData231
noncomputable def rowData232 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 74)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u232 : ℕ := Short.expand stream stride rowData232
noncomputable def rowData233 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 75)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u233 : ℕ := Short.expand stream stride rowData233
noncomputable def rowData234 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 76)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u234 : ℕ := Short.expand stream stride rowData234
noncomputable def rowData235 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 77)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u235 : ℕ := Short.expand stream stride rowData235
noncomputable def rowData236 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 77)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u236 : ℕ := Short.expand stream stride rowData236
noncomputable def rowData237 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 102)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u237 : ℕ := Short.expand stream stride rowData237
noncomputable def rowData238 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 103)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u238 : ℕ := Short.expand stream stride rowData238
noncomputable def rowData239 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 104)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u239 : ℕ := Short.expand stream stride rowData239
noncomputable def rowData240 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 104)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u240 : ℕ := Short.expand stream stride rowData240
noncomputable def rowData241 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 78)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u241 : ℕ := Short.expand stream stride rowData241
noncomputable def rowData242 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 79)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u242 : ℕ := Short.expand stream stride rowData242
noncomputable def rowData243 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 80)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u243 : ℕ := Short.expand stream stride rowData243
noncomputable def rowData244 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 80)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u244 : ℕ := Short.expand stream stride rowData244
noncomputable def rowData245 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 105)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u245 : ℕ := Short.expand stream stride rowData245
noncomputable def rowData246 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 105)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u246 : ℕ := Short.expand stream stride rowData246
noncomputable def rowData247 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 106)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u247 : ℕ := Short.expand stream stride rowData247
noncomputable def rowData248 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 107)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u248 : ℕ := Short.expand stream stride rowData248
noncomputable def rowData249 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 107)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u249 : ℕ := Short.expand stream stride rowData249
noncomputable def rowData250 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u250 : ℕ := Short.expand stream stride rowData250
noncomputable def rowData251 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u251 : ℕ := Short.expand stream stride rowData251
noncomputable def rowData252 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u252 : ℕ := Short.expand stream stride rowData252
noncomputable def rowData253 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u253 : ℕ := Short.expand stream stride rowData253
noncomputable def rowData254 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 83)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u254 : ℕ := Short.expand stream stride rowData254
noncomputable def rowData255 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 84)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u255 : ℕ := Short.expand stream stride rowData255
noncomputable def rowData256 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 84)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u256 : ℕ := Short.expand stream stride rowData256
noncomputable def rowData257 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 85)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u257 : ℕ := Short.expand stream stride rowData257
noncomputable def rowData258 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 85)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u258 : ℕ := Short.expand stream stride rowData258
noncomputable def rowData259 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 86)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u259 : ℕ := Short.expand stream stride rowData259
noncomputable def rowData260 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 87)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u260 : ℕ := Short.expand stream stride rowData260
noncomputable def rowData261 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 88)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u261 : ℕ := Short.expand stream stride rowData261
noncomputable def rowData262 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 89)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u262 : ℕ := Short.expand stream stride rowData262
noncomputable def rowData263 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 90)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u263 : ℕ := Short.expand stream stride rowData263
noncomputable def rowData264 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 91)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u264 : ℕ := Short.expand stream stride rowData264
noncomputable def rowData265 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 91)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u265 : ℕ := Short.expand stream stride rowData265
noncomputable def rowData266 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 92)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u266 : ℕ := Short.expand stream stride rowData266
noncomputable def rowData267 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 93)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u267 : ℕ := Short.expand stream stride rowData267
noncomputable def rowData268 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 109)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u268 : ℕ := Short.expand stream stride rowData268
noncomputable def rowData269 : ℕ := by
  run_tac
    let v := proposeShift gatePath8 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u269 : ℕ := Short.expand stream stride rowData269
noncomputable def rowData270 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 94)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u270 : ℕ := Short.expand stream stride rowData270
noncomputable def rowData271 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 95)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u271 : ℕ := Short.expand stream stride rowData271
noncomputable def rowData272 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 96)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u272 : ℕ := Short.expand stream stride rowData272
noncomputable def rowData273 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 96)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u273 : ℕ := Short.expand stream stride rowData273
noncomputable def rowData274 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 97)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u274 : ℕ := Short.expand stream stride rowData274
noncomputable def rowData275 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 98)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u275 : ℕ := Short.expand stream stride rowData275
noncomputable def rowData276 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 99)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u276 : ℕ := Short.expand stream stride rowData276
noncomputable def rowData277 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 100)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u277 : ℕ := Short.expand stream stride rowData277
noncomputable def rowData278 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 52)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u278 : ℕ := Short.expand stream stride rowData278
noncomputable def rowData279 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 52)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u279 : ℕ := Short.expand stream stride rowData279
noncomputable def rowData280 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 52)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u280 : ℕ := Short.expand stream stride rowData280
noncomputable def rowData281 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 101)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u281 : ℕ := Short.expand stream stride rowData281
noncomputable def rowData282 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 110)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u282 : ℕ := Short.expand stream stride rowData282
noncomputable def rowData283 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 110)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u283 : ℕ := Short.expand stream stride rowData283
noncomputable def rowData284 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 126)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u284 : ℕ := Short.expand stream stride rowData284
noncomputable def rowData285 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 127)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u285 : ℕ := Short.expand stream stride rowData285
noncomputable def rowData286 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 128)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u286 : ℕ := Short.expand stream stride rowData286
noncomputable def rowData287 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 128)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u287 : ℕ := Short.expand stream stride rowData287
noncomputable def rowData288 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x741f4ca76934476fae400000000000000387900a0000000000001ec00000000000,0), (0x9b982c022006c0a064790454cdde75cd89bdf01875e724f0bb819b13be9d3d7cc940000000000000,1), (0x12000004be6801d91c8147cba346339b88154073626b49c005a4858060200d901c0a5820005808,2), (0x1242a1fbb5526caf2255e41e185a9b283780540ee200c3cc16102200a900e541d89c2b04cf3e804e,3), (0x76ea988afda90cf0f82ca36ae8395b5c45223533,4)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u288 : ℕ := Short.expand stream stride rowData288
noncomputable def rowData289 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 132)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u289 : ℕ := Short.expand stream stride rowData289
noncomputable def rowData290 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 150)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u290 : ℕ := Short.expand stream stride rowData290
noncomputable def rowData291 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 85)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u291 : ℕ := Short.expand stream stride rowData291
noncomputable def rowData292 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 126)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u292 : ℕ := Short.expand stream stride rowData292
noncomputable def rowData293 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 140)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u293 : ℕ := Short.expand stream stride rowData293
noncomputable def rowData294 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 128)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u294 : ℕ := Short.expand stream stride rowData294
noncomputable def rowData295 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x1953090bae6f6aa330cc0000000000000012fe02000000000000002400000000000,0), (0x51e59901601c011016c805e46902c02871a9789e83657ecf50f0336d8e58578d1f54000000000000,1), (0x38060002d6f776022774b91a38de1469e5ca1555ecf355f4c004a0ad01e0c9ed34481e1008299c10,2), (0x6b240c00000281c83ea00000aa1bc1a038e03804ccc1cdb818c8300d8a80ed80b7455401a2088084,3), (0x6b86976f48f51e8f454a1ab533e6b40e25df091972dadb98f,4)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u295 : ℕ := Short.expand stream stride rowData295
noncomputable def rowData296 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 131)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u296 : ℕ := Short.expand stream stride rowData296
noncomputable def rowData297 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 101)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u297 : ℕ := Short.expand stream stride rowData297
noncomputable def rowData298 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 140)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u298 : ℕ := Short.expand stream stride rowData298
noncomputable def rowData299 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x789ae0bc0a01400420000000000000002f6003a00000000000000000000000000,0), (0x215c1881a03c4000468300120c0000000003d256e01b10d0028016d0000406800000000000000000,1), (0x4844020e6f2078af82e6ee40daac9bb5d55cbadd20002c190280b7394eec0e0813a39817,2), (0x36001814000000000000000b83a70380ce8017c98182834006220454057c4000626000000,3), (0x560fb73a401694d4ef400000000084b400001f8440000000001a80,4)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u299 : ℕ := Short.expand stream stride rowData299
noncomputable def rowData300 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 187)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u300 : ℕ := Short.expand stream stride rowData300
noncomputable def rowData301 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 187)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u301 : ℕ := Short.expand stream stride rowData301
noncomputable def rowData302 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 105)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u302 : ℕ := Short.expand stream stride rowData302
noncomputable def rowData303 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 188)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u303 : ℕ := Short.expand stream stride rowData303
noncomputable def rowData304 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 188)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u304 : ℕ := Short.expand stream stride rowData304
noncomputable def rowData305 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 189)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u305 : ℕ := Short.expand stream stride rowData305
noncomputable def rowData306 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 189)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u306 : ℕ := Short.expand stream stride rowData306
noncomputable def rowData307 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 150)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u307 : ℕ := Short.expand stream stride rowData307
noncomputable def rowData308 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 190)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u308 : ℕ := Short.expand stream stride rowData308
noncomputable def rowData309 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 190)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u309 : ℕ := Short.expand stream stride rowData309
noncomputable def rowData310 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 250)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u310 : ℕ := Short.expand stream stride rowData310
noncomputable def rowData311 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 81)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u311 : ℕ := Short.expand stream stride rowData311
noncomputable def rowData312 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 311)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u312 : ℕ := Short.expand stream stride rowData312
noncomputable def rowData313 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u313 : ℕ := Short.expand stream stride rowData313
noncomputable def rowData314 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u314 : ℕ := Short.expand stream stride rowData314
noncomputable def rowData315 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 108)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u315 : ℕ := Short.expand stream stride rowData315
noncomputable def rowData316 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 193)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u316 : ℕ := Short.expand stream stride rowData316
noncomputable def rowData317 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 193)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u317 : ℕ := Short.expand stream stride rowData317
noncomputable def rowData318 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u318 : ℕ := Short.expand stream stride rowData318
noncomputable def rowData319 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u319 : ℕ := Short.expand stream stride rowData319
noncomputable def rowData320 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 46)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u320 : ℕ := Short.expand stream stride rowData320
noncomputable def rowData321 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 199)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u321 : ℕ := Short.expand stream stride rowData321
noncomputable def rowData322 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 199)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u322 : ℕ := Short.expand stream stride rowData322
noncomputable def rowData323 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 200)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u323 : ℕ := Short.expand stream stride rowData323
noncomputable def rowData324 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 200)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u324 : ℕ := Short.expand stream stride rowData324
noncomputable def rowData325 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 201)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u325 : ℕ := Short.expand stream stride rowData325
noncomputable def rowData326 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 201)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u326 : ℕ := Short.expand stream stride rowData326
noncomputable def rowData327 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 47)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u327 : ℕ := Short.expand stream stride rowData327
noncomputable def rowData328 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 92)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u328 : ℕ := Short.expand stream stride rowData328
noncomputable def rowData329 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 93)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u329 : ℕ := Short.expand stream stride rowData329
noncomputable def rowData330 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 93)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u330 : ℕ := Short.expand stream stride rowData330
noncomputable def rowData331 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 109)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u331 : ℕ := Short.expand stream stride rowData331
noncomputable def rowData332 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 109)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u332 : ℕ := Short.expand stream stride rowData332
noncomputable def rowData333 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 109)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u333 : ℕ := Short.expand stream stride rowData333
noncomputable def rowData334 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 156)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u334 : ℕ := Short.expand stream stride rowData334
noncomputable def rowData335 : ℕ := by
  run_tac
    let v := proposeShift gatePath7 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u335 : ℕ := Short.expand stream stride rowData335
noncomputable def rowData336 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 97)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u336 : ℕ := Short.expand stream stride rowData336
noncomputable def rowData337 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 98)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u337 : ℕ := Short.expand stream stride rowData337
noncomputable def rowData338 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 98)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u338 : ℕ := Short.expand stream stride rowData338
noncomputable def rowData339 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 99)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u339 : ℕ := Short.expand stream stride rowData339
noncomputable def rowData340 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 99)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u340 : ℕ := Short.expand stream stride rowData340
noncomputable def rowData341 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 99)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u341 : ℕ := Short.expand stream stride rowData341
noncomputable def rowData342 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 160)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u342 : ℕ := Short.expand stream stride rowData342
noncomputable def rowData343 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 124)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u343 : ℕ := Short.expand stream stride rowData343
noncomputable def rowData344 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 133)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u344 : ℕ := Short.expand stream stride rowData344
noncomputable def rowData345 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 133)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u345 : ℕ := Short.expand stream stride rowData345
noncomputable def rowData346 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 125)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u346 : ℕ := Short.expand stream stride rowData346
noncomputable def rowData347 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 125)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u347 : ℕ := Short.expand stream stride rowData347
noncomputable def rowData348 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 125)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u348 : ℕ := Short.expand stream stride rowData348
noncomputable def rowData349 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 164)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u349 : ℕ := Short.expand stream stride rowData349
noncomputable def rowData350 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u350 : ℕ := Short.expand stream stride rowData350
noncomputable def rowData351 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 168)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u351 : ℕ := Short.expand stream stride rowData351
noncomputable def rowData352 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 169)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u352 : ℕ := Short.expand stream stride rowData352
noncomputable def rowData353 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 170)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u353 : ℕ := Short.expand stream stride rowData353
noncomputable def rowData354 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 116)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u354 : ℕ := Short.expand stream stride rowData354
noncomputable def rowData355 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 172)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u355 : ℕ := Short.expand stream stride rowData355
noncomputable def rowData356 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 118)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u356 : ℕ := Short.expand stream stride rowData356
noncomputable def rowData357 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 174)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u357 : ℕ := Short.expand stream stride rowData357
noncomputable def rowData358 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 175)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u358 : ℕ := Short.expand stream stride rowData358
noncomputable def rowData359 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 176)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u359 : ℕ := Short.expand stream stride rowData359
noncomputable def rowData360 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 121)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u360 : ℕ := Short.expand stream stride rowData360
noncomputable def rowData361 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 177)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u361 : ℕ := Short.expand stream stride rowData361
noncomputable def rowData362 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 178)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u362 : ℕ := Short.expand stream stride rowData362
noncomputable def rowData363 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 179)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u363 : ℕ := Short.expand stream stride rowData363
noncomputable def rowData364 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 123)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u364 : ℕ := Short.expand stream stride rowData364
noncomputable def rowData365 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 130)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u365 : ℕ := Short.expand stream stride rowData365
noncomputable def rowData366 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 130)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u366 : ℕ := Short.expand stream stride rowData366
noncomputable def rowData367 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 130)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u367 : ℕ := Short.expand stream stride rowData367
noncomputable def rowData368 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 136)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u368 : ℕ := Short.expand stream stride rowData368
noncomputable def rowData369 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 136)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u369 : ℕ := Short.expand stream stride rowData369
noncomputable def rowData370 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 136)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u370 : ℕ := Short.expand stream stride rowData370
noncomputable def rowData371 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u371 : ℕ := Short.expand stream stride rowData371
noncomputable def rowData372 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u372 : ℕ := Short.expand stream stride rowData372
noncomputable def rowData373 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u373 : ℕ := Short.expand stream stride rowData373
noncomputable def rowData374 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u374 : ℕ := Short.expand stream stride rowData374
noncomputable def rowData375 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u375 : ℕ := Short.expand stream stride rowData375
noncomputable def rowData376 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u376 : ℕ := Short.expand stream stride rowData376
noncomputable def rowData377 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u377 : ℕ := Short.expand stream stride rowData377
noncomputable def rowData378 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u378 : ℕ := Short.expand stream stride rowData378
noncomputable def rowData379 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u379 : ℕ := Short.expand stream stride rowData379
noncomputable def rowData380 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u380 : ℕ := Short.expand stream stride rowData380
noncomputable def rowData381 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u381 : ℕ := Short.expand stream stride rowData381
noncomputable def rowData382 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u382 : ℕ := Short.expand stream stride rowData382
noncomputable def rowData383 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u383 : ℕ := Short.expand stream stride rowData383
noncomputable def rowData384 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u384 : ℕ := Short.expand stream stride rowData384
noncomputable def rowData385 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u385 : ℕ := Short.expand stream stride rowData385
noncomputable def rowData386 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u386 : ℕ := Short.expand stream stride rowData386
noncomputable def rowData387 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u387 : ℕ := Short.expand stream stride rowData387
noncomputable def rowData388 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u388 : ℕ := Short.expand stream stride rowData388
noncomputable def rowData389 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u389 : ℕ := Short.expand stream stride rowData389
noncomputable def rowData390 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u390 : ℕ := Short.expand stream stride rowData390
noncomputable def rowData391 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u391 : ℕ := Short.expand stream stride rowData391
noncomputable def rowData392 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u392 : ℕ := Short.expand stream stride rowData392
noncomputable def rowData393 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u393 : ℕ := Short.expand stream stride rowData393
noncomputable def rowData394 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u394 : ℕ := Short.expand stream stride rowData394
noncomputable def rowData395 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u395 : ℕ := Short.expand stream stride rowData395
noncomputable def rowData396 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x101206828000000d70000000000000003de002a00000000000000000000000000,0), (0xdacf7183c0ae814055a8003034812000000f40800034500018800000657804800000000000000000,1), (0xd8759a73a6c71806935223635e6f74c50b53a287430bda7ba004d80a02e01818004809c82cc2b809,2), (0x1404c0000000000000000000000a0013034007840306c00d03a0060000641ec62b012c1c792b4,3), (0xa9dd22c5d6ab6c89b85d0bcac58000b8000000130000000000000000000000000000000000000000,4), (0x90f88ed4946b9329c9b5aa9581410611c5274162a884dadd3d15468f72072e6aa51d939ae7710ebc,5), (0xbb9d7c9b51b4f10,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u396 : ℕ := Short.expand stream stride rowData396
private noncomputable def inboundM1D1T0 : ℕ := combine [u145, u147, u143, u87, u141, u138, u77, u104, u80, u105, u107, u84]
private noncomputable def outgoingM1D1T0 : ℕ := combine [u207, u209, u212, u216, u221, u225, u236, u240, u244, u246, u249, u256]
private theorem routeM1D1T0 : AffineBundle.Follows s 32 inboundM1D1T0 outgoingM1D1T0 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D1T1 : ℕ := combine [u85, u89, u90, u91, u92, u93, u109, u94, u95, u96, u97, u98]
private noncomputable def outgoingM1D1T1 : ℕ := combine [u257, u262, u263, u264, u266, u267, u268, u270, u271, u272, u274, u275]
private theorem routeM1D1T1 : AffineBundle.Follows s 32 inboundM1D1T1 outgoingM1D1T1 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D1T2 : ℕ := combine [u99, u110, u128, u132, u150, u126, u140, u131, u101, u187, u188, u189]
private noncomputable def outgoingM1D1T2 : ℕ := combine [u276, u282, u286, u289, u290, u292, u293, u296, u297, u300, u303, u305]
private theorem routeM1D1T2 : AffineBundle.Follows s 32 inboundM1D1T2 outgoingM1D1T2 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D1T3 : ℕ := combine [u190, u250, u311, u193, u199, u200, u201, u288, u295, u299]
private noncomputable def outgoingM1D1T3 : ℕ := combine [u308, u310, u312, u316, u321, u323, u325, u389, u391, u394]
private theorem routeM1D1T3 : AffineBundle.Follows s 32 inboundM1D1T3 outgoingM1D1T3 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D0T0 : ℕ := combine [u147, u145, u143, u141, u138, u74, u75, u76, u77, u102, u103, u104]
private noncomputable def outgoingM1D0T0 : ℕ := combine [u208, u214, u217, u227, u230, u232, u233, u234, u235, u237, u238, u239]
private theorem routeM1D0T0 : AffineBundle.Follows s 1 inboundM1D0T0 outgoingM1D0T0 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D0T1 : ℕ := combine [u78, u79, u80, u105, u106, u107, u108, u82, u83, u84, u86, u87]
private noncomputable def outgoingM1D0T1 : ℕ := combine [u241, u242, u243, u245, u247, u248, u251, u253, u254, u255, u259, u260]
private theorem routeM1D0T1 : AffineBundle.Follows s 1 inboundM1D0T1 outgoingM1D0T1 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D0T2 : ℕ := combine [u88, u85, u128, u140, u299]
private noncomputable def outgoingM1D0T2 : ℕ := combine [u261, u291, u294, u298, u393]
private theorem routeM1D0T2 : AffineBundle.Follows s 1 inboundM1D0T2 outgoingM1D0T2 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D2T0 : ℕ := combine [u136, u138, u141, u130, u135, u108, u85, u91, u96, u100, u101, u110]
private noncomputable def outgoingM1D2T0 : ℕ := combine [u219, u220, u222, u224, u229, u252, u258, u265, u273, u277, u281, u283]
private theorem routeM1D2T0 : AffineBundle.Follows s 1024 inboundM1D2T0 outgoingM1D2T0 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D2T1 : ℕ := combine [u126, u127, u128, u187, u105, u188, u189, u150, u190, u193, u199, u200]
private noncomputable def outgoingM1D2T1 : ℕ := combine [u284, u285, u287, u301, u302, u304, u306, u307, u309, u317, u322, u324]
private theorem routeM1D2T1 : AffineBundle.Follows s 1024 inboundM1D2T1 outgoingM1D2T1 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D2T2 : ℕ := combine [u201, u156, u160, u164, u168, u169, u170, u172, u174, u175, u176, u177]
private noncomputable def outgoingM1D2T2 : ℕ := combine [u326, u334, u342, u349, u351, u352, u353, u355, u357, u358, u359, u361]
private theorem routeM1D2T2 : AffineBundle.Follows s 1024 inboundM1D2T2 outgoingM1D2T2 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D2T3 : ℕ := combine [u178, u179, u288, u295, u299]
private noncomputable def outgoingM1D2T3 : ℕ := combine [u362, u363, u390, u392, u395]
private theorem routeM1D2T3 : AffineBundle.Follows s 1024 inboundM1D2T3 outgoingM1D2T3 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D4T0 : ℕ := combine [u81, u52, u108, u82, u93, u109, u98, u99, u133, u125, u130, u136]
private noncomputable def outgoingM1D4T0 : ℕ := combine [u250, u279, u314, u318, u330, u332, u338, u340, u345, u347, u366, u369]
private theorem routeM1D4T0 : AffineBundle.Follows s 1048576 inboundM1D4T0 outgoingM1D4T0 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D4T1 : ℕ := combine [u138, u141, u143, u145, u147, u155]
private noncomputable def outgoingM1D4T1 : ℕ := combine [u372, u375, u378, u381, u384, u387]
private theorem routeM1D4T1 : AffineBundle.Follows s 1048576 inboundM1D4T1 outgoingM1D4T1 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D3T0 : ℕ := combine [u52, u108, u92, u93, u109, u97, u98, u99, u124, u133, u125, u130]
private noncomputable def outgoingM1D3T0 : ℕ := combine [u278, u313, u328, u329, u331, u336, u337, u339, u343, u344, u346, u365]
private theorem routeM1D3T0 : AffineBundle.Follows s 32768 inboundM1D3T0 outgoingM1D3T0 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D3T1 : ℕ := combine [u136, u138, u141, u143, u145, u147, u155]
private noncomputable def outgoingM1D3T1 : ℕ := combine [u368, u371, u374, u377, u380, u383, u386]
private theorem routeM1D3T1 : AffineBundle.Follows s 32768 inboundM1D3T1 outgoingM1D3T1 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D5T0 : ℕ := combine [u52, u81, u108, u82, u109, u99, u125, u130, u136, u138, u141, u143]
private noncomputable def outgoingM1D5T0 : ℕ := combine [u280, u311, u315, u319, u333, u341, u348, u367, u370, u373, u376, u379]
private theorem routeM1D5T0 : AffineBundle.Follows s 33554432 inboundM1D5T0 outgoingM1D5T0 :=
  AffineBundle.follow readyGate5 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D5T1 : ℕ := combine [u145, u147, u155]
private noncomputable def outgoingM1D5T1 : ℕ := combine [u382, u385, u388]
private theorem routeM1D5T1 : AffineBundle.Follows s 33554432 inboundM1D5T1 outgoingM1D5T1 :=
  AffineBundle.follow readyGate5 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM1D6T0 : ℕ := combine [u46, u47, u114, u116, u118, u121, u123]
private noncomputable def outgoingM1D6T0 : ℕ := combine [u320, u327, u350, u354, u356, u360, u364]
private theorem routeM1D6T0 : AffineBundle.Follows s 1073741824 inboundM1D6T0 outgoingM1D6T0 :=
  AffineBundle.follow readyGate6 (by decide +kernel) (by decide +kernel)
theorem g207 : Good s u207 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 0 (by decide) u207 g145 (by decide +kernel) (by decide +kernel)
theorem g208 : Good s u208 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 0 (by decide) u208 g147 (by decide +kernel) (by decide +kernel)
theorem g209 : Good s u209 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 5 (by decide) u209 g147 (by decide +kernel) (by decide +kernel)
theorem g210 : Good s u210 :=
  Short.verify (d:=stride) hs stream_ok u210 [(0x2a0f6da0000008e0000000000000000a9002400000000000000000000000000,bundle0), (0xd745e1030084c0b0042000300980c000000603200017700017280000706302800000000000000000,bundle1), (0xc445272151d51200182ee4e76909e2f25c059e373ef9c88ca003cc0b02c0880200240d08295da811,bundle2)] (Packet.join (Packet.add 22 g192 (Packet.add 21 g193 (Packet.add 9 g194 (Packet.add 24 g195 (Packet.add 17 g196 (Packet.add 12 g197 (Packet.add 17 g198 (Packet.add 12 g199 (Packet.add 16 g200 (Packet.add 17 g201 (Packet.add 4 g202 (Packet.add 23 g203 (partial_zero s))))))))))))) (Packet.add 21 g204 (Packet.add 13 g207 (Packet.add 18 g208 (Packet.add 24 g209 (Packet.add 4 g206 (partial_zero s))))))) (by decide +kernel)
theorem g211 : Good s u211 :=
  AffineQuick.move hs ready readyGate9 u211 g37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g212 : Good s u212 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 10 (by decide) u212 g143 (by decide +kernel) (by decide +kernel)
theorem g213 : Good s u213 :=
  Short.verify (d:=stride) hs stream_ok u213 [(0x10000000000000020000000000000000120000000000000000000000000000000,bundle0), (0x3ef4dc83200080d05b1200200000000000035f200015200000000000000000000000000000000000,bundle1), (0x13c5db0090cc8018711a4a5ea6362c5c33216a2efa00000020160983a005c1c102a00301d,bundle2)] (Packet.add 30 g211 (Packet.add 1 g212 (Packet.add 10 g209 (Packet.add 7 g210 (partial_zero s))))) (by decide +kernel)
theorem g214 : Good s u214 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 5 (by decide) u214 g145 (by decide +kernel) (by decide +kernel)
theorem g215 : Good s u215 :=
  Short.verify (d:=stride) hs stream_ok u215 [(0x601a01c58000000cbc0000000000000009e003200000000000000000000000000,bundle0), (0x7525db81a01141a005aa00240a0300000000a9600038700008680000580903c00000000000000000,bundle1), (0x30d8335f05f06c051fd738da23ed316a6b90d153d62d41f22004a8080240502e002c027831c6c018,bundle2)] (Packet.join (Packet.add 27 g192 (Packet.add 1 g193 (Packet.add 19 g194 (Packet.add 15 g195 (Packet.add 3 g196 (Packet.add 27 g197 (Packet.add 18 g198 (Packet.add 16 g199 (Packet.add 16 g200 (Packet.add 7 g201 (Packet.add 20 g202 (Packet.add 23 g203 (partial_zero s))))))))))))) (Packet.add 1 g204 (Packet.add 9 g212 (Packet.add 22 g214 (Packet.add 16 g207 (Packet.add 5 g209 (Packet.add 2 g206 (Packet.add 23 g210 (Packet.add 12 g213 (partial_zero s)))))))))) (by decide +kernel)
theorem g216 : Good s u216 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 15 (by decide) u216 g87 (by decide +kernel) (by decide +kernel)
theorem g217 : Good s u217 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 10 (by decide) u217 g143 (by decide +kernel) (by decide +kernel)
theorem g218 : Good s u218 :=
  Short.verify (d:=stride) hs stream_ok u218 [(0x80240eb6e0000006440000000000000031d002400000000000000000000000000,bundle0), (0x7d974383403ec1e0048f000c0701800000031880003b30000fa000006b9e07800000000000000000,bundle1), (0x44eef83da2849a007425d2940f11c82b344ee26b51014d66a0036001826018140024085832181000,bundle2)] (Packet.join (Packet.add 4 g192 (Packet.add 4 g193 (Packet.add 6 g194 (Packet.add 5 g195 (Packet.add 26 g196 (Packet.add 7 g216 (Packet.add 16 g197 (Packet.add 17 g198 (Packet.add 25 g199 (Packet.add 10 g200 (Packet.add 21 g201 (Packet.add 27 g202 (partial_zero s))))))))))))) (Packet.add 20 g203 (Packet.add 21 g204 (Packet.add 26 g211 (Packet.add 24 g217 (Packet.add 30 g207 (Packet.add 19 g209 (Packet.add 24 g206 (Packet.add 28 g210 (Packet.add 13 g213 (Packet.add 13 g215 (partial_zero s)))))))))))) (by decide +kernel)
theorem g219 : Good s u219 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 0 (by decide) u219 g136 (by decide +kernel) (by decide +kernel)
theorem g220 : Good s u220 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 5 (by decide) u220 g138 (by decide +kernel) (by decide +kernel)
theorem g221 : Good s u221 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 20 (by decide) u221 g141 (by decide +kernel) (by decide +kernel)
theorem g222 : Good s u222 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 10 (by decide) u222 g141 (by decide +kernel) (by decide +kernel)
theorem g223 : Good s u223 :=
  Short.verify (d:=stride) hs stream_ok u223 [(0xe0000000000000090000000000000000260000000000000000000000000000000,bundle0), (0x5ecb85016004418046a2002c00000000000a0c000018300000000000000000000000000000000000,bundle1), (0x285d47408a618c03ad0b5a227b07ca0a3f5b51eec6000000d8040083a00701ad80e00181d,bundle2)] (Packet.add 16 g211 (Packet.add 10 g219 (Packet.add 8 g220 (Packet.add 21 g221 (Packet.add 9 g222 (Packet.add 18 g207 (Packet.add 11 g209 (Packet.add 15 g206 (Packet.add 19 g210 (Packet.add 18 g213 (Packet.add 2 g215 (Packet.add 27 g218 (partial_zero s))))))))))))) (by decide +kernel)
theorem g224 : Good s u224 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 15 (by decide) u224 g130 (by decide +kernel) (by decide +kernel)
theorem g225 : Good s u225 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 25 (by decide) u225 g138 (by decide +kernel) (by decide +kernel)
theorem g226 : Good s u226 :=
  Short.verify (d:=stride) hs stream_ok u226 [(0xc8000000000000030000000000000000020000000000000000000000000000000,bundle0), (0xac869081c00380e062e60002000000000005be200008600000000000000000000000000000000000,bundle1), (0x242d65807be2bd640d6e020e6b118e3a44101aac8e000000682c04830006008c01c000415,bundle2)] (Packet.join (Packet.add 4 g211 (Packet.add 13 g224 (Packet.add 8 g219 (Packet.add 18 g225 (Packet.add 10 g220 (Packet.add 18 g222 (Packet.add 2 g207 (Packet.add 21 g209 (Packet.add 17 g206 (Packet.add 5 g210 (Packet.add 29 g213 (Packet.add 5 g215 (partial_zero s))))))))))))) (Packet.add 29 g218 (Packet.add 23 g223 (partial_zero s)))) (by decide +kernel)
theorem g227 : Good s u227 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 15 (by decide) u227 g141 (by decide +kernel) (by decide +kernel)
theorem g228 : Good s u228 :=
  Short.verify (d:=stride) hs stream_ok u228 [(0x201802f8400000091400000000000000193001c00000000000000000000000000,bundle0), (0x98cd72022085812064b3001e0e0220000006dfa0001590001ce80000339d04000000000000000000,bundle1), (0xcc2bd4b27424020702f5876ab9d2c968e334977489b4a12ee001a6070360e03c005419100193f81e,bundle2)] (Packet.join (Packet.add 19 g192 (Packet.add 9 g193 (Packet.add 30 g194 (Packet.add 11 g195 (Packet.add 20 g196 (Packet.add 12 g216 (Packet.add 23 g197 (Packet.add 10 g198 (Packet.add 25 g199 (Packet.add 27 g200 (Packet.add 29 g201 (Packet.add 25 g202 (partial_zero s))))))))))))) (Packet.join (Packet.add 16 g203 (Packet.add 11 g204 (Packet.add 28 g211 (Packet.add 29 g219 (Packet.add 23 g225 (Packet.add 17 g220 (Packet.add 8 g227 (Packet.add 23 g222 (Packet.add 27 g207 (Packet.add 3 g209 (Packet.add 12 g206 (Packet.add 21 g210 (partial_zero s))))))))))))) (Packet.add 18 g213 (Packet.add 8 g215 (Packet.add 1 g218 (Packet.add 4 g223 (Packet.add 24 g226 (partial_zero s)))))))) (by decide +kernel)
theorem g229 : Good s u229 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 20 (by decide) u229 g135 (by decide +kernel) (by decide +kernel)
theorem g230 : Good s u230 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 20 (by decide) u230 g138 (by decide +kernel) (by decide +kernel)
theorem g231 : Good s u231 :=
  Short.verify (d:=stride) hs stream_ok u231 [(0x4062500000003ec000000000000001a5000200000000000000000000000000,bundle0), (0xaadde40180f341105d7c00380201e000000677a0002e60000960000006d406c00000000000000000,bundle1), (0xeef3d4b9af615a09811811ab2b06c6720c23b8249b087cbc4000560a8140a82c00541c503101940a,bundle2)] (Packet.join (Packet.add 30 g192 (Packet.add 24 g193 (Packet.add 20 g194 (Packet.add 29 g195 (Packet.add 2 g196 (Packet.add 30 g216 (Packet.add 26 g197 (Packet.add 14 g198 (Packet.add 6 g199 (Packet.add 3 g200 (Packet.add 28 g201 (Packet.add 30 g202 (partial_zero s))))))))))))) (Packet.join (Packet.add 10 g203 (Packet.add 25 g204 (Packet.add 29 g211 (Packet.add 20 g229 (Packet.add 23 g224 (Packet.add 18 g219 (Packet.add 11 g230 (Packet.add 3 g220 (Packet.add 5 g222 (Packet.add 23 g207 (Packet.add 28 g209 (Packet.add 30 g206 (partial_zero s))))))))))))) (Packet.add 23 g210 (Packet.add 22 g213 (Packet.add 21 g215 (Packet.add 14 g218 (Packet.add 19 g223 (Packet.add 10 g226 (Packet.add 24 g228 (partial_zero s)))))))))) (by decide +kernel)
theorem g232 : Good s u232 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 25 (by decide) u232 g74 (by decide +kernel) (by decide +kernel)
theorem g233 : Good s u233 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 30 (by decide) u233 g75 (by decide +kernel) (by decide +kernel)
theorem g234 : Good s u234 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 35 (by decide) u234 g76 (by decide +kernel) (by decide +kernel)
theorem g235 : Good s u235 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 40 (by decide) u235 g77 (by decide +kernel) (by decide +kernel)
theorem g236 : Good s u236 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 30 (by decide) u236 g77 (by decide +kernel) (by decide +kernel)
theorem g237 : Good s u237 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 45 (by decide) u237 g102 (by decide +kernel) (by decide +kernel)
theorem g238 : Good s u238 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 50 (by decide) u238 g103 (by decide +kernel) (by decide +kernel)
theorem g239 : Good s u239 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T0 55 (by decide) u239 g104 (by decide +kernel) (by decide +kernel)
theorem g240 : Good s u240 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 35 (by decide) u240 g104 (by decide +kernel) (by decide +kernel)
theorem g241 : Good s u241 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 0 (by decide) u241 g78 (by decide +kernel) (by decide +kernel)
theorem g242 : Good s u242 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 5 (by decide) u242 g79 (by decide +kernel) (by decide +kernel)
theorem g243 : Good s u243 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 10 (by decide) u243 g80 (by decide +kernel) (by decide +kernel)
theorem g244 : Good s u244 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 40 (by decide) u244 g80 (by decide +kernel) (by decide +kernel)
theorem g245 : Good s u245 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 15 (by decide) u245 g105 (by decide +kernel) (by decide +kernel)
theorem g246 : Good s u246 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 45 (by decide) u246 g105 (by decide +kernel) (by decide +kernel)
theorem g247 : Good s u247 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 20 (by decide) u247 g106 (by decide +kernel) (by decide +kernel)
theorem g248 : Good s u248 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 25 (by decide) u248 g107 (by decide +kernel) (by decide +kernel)
theorem g249 : Good s u249 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 50 (by decide) u249 g107 (by decide +kernel) (by decide +kernel)
theorem g250 : Good s u250 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 0 (by decide) u250 g81 (by decide +kernel) (by decide +kernel)
theorem g251 : Good s u251 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 30 (by decide) u251 g108 (by decide +kernel) (by decide +kernel)
theorem g252 : Good s u252 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 25 (by decide) u252 g108 (by decide +kernel) (by decide +kernel)
theorem g253 : Good s u253 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 35 (by decide) u253 g82 (by decide +kernel) (by decide +kernel)
theorem g254 : Good s u254 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 40 (by decide) u254 g83 (by decide +kernel) (by decide +kernel)
theorem g255 : Good s u255 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 45 (by decide) u255 g84 (by decide +kernel) (by decide +kernel)
noncomputable def grid3 : List ℕ := [rowData192, rowData193, rowData194, rowData195, rowData196, rowData197, rowData198, rowData199, rowData200, rowData201, rowData202, rowData203, rowData204, rowData205, rowData206, rowData207, rowData208, rowData209, rowData210, rowData211, rowData212, rowData213, rowData214, rowData215, rowData216, rowData217, rowData218, rowData219, rowData220, rowData221, rowData222, rowData223, rowData224, rowData225, rowData226, rowData227, rowData228, rowData229, rowData230, rowData231, rowData232, rowData233, rowData234, rowData235, rowData236, rowData237, rowData238, rowData239, rowData240, rowData241, rowData242, rowData243, rowData244, rowData245, rowData246, rowData247, rowData248, rowData249, rowData250, rowData251, rowData252, rowData253, rowData254, rowData255]
noncomputable def bundle3 : Short.Bucket s stream stride :=
  ⟨grid3,by decide +kernel,directPush (x:=rowData192) (by decide +kernel) g192 (directPush (x:=rowData193) (by decide +kernel) g193 (directPush (x:=rowData194) (by decide +kernel) g194 (directPush (x:=rowData195) (by decide +kernel) g195 (directPush (x:=rowData196) (by decide +kernel) g196 (directPush (x:=rowData197) (by decide +kernel) g197 (directPush (x:=rowData198) (by decide +kernel) g198 (directPush (x:=rowData199) (by decide +kernel) g199 (directPush (x:=rowData200) (by decide +kernel) g200 (directPush (x:=rowData201) (by decide +kernel) g201 (directPush (x:=rowData202) (by decide +kernel) g202 (directPush (x:=rowData203) (by decide +kernel) g203 (directPush (x:=rowData204) (by decide +kernel) g204 (directPush (x:=rowData205) (by decide +kernel) g205 (directPush (x:=rowData206) (by decide +kernel) g206 (directPush (x:=rowData207) (by decide +kernel) g207 (directPush (x:=rowData208) (by decide +kernel) g208 (directPush (x:=rowData209) (by decide +kernel) g209 (directPush (x:=rowData210) (by decide +kernel) g210 (directPush (x:=rowData211) (by decide +kernel) g211 (directPush (x:=rowData212) (by decide +kernel) g212 (directPush (x:=rowData213) (by decide +kernel) g213 (directPush (x:=rowData214) (by decide +kernel) g214 (directPush (x:=rowData215) (by decide +kernel) g215 (directPush (x:=rowData216) (by decide +kernel) g216 (directPush (x:=rowData217) (by decide +kernel) g217 (directPush (x:=rowData218) (by decide +kernel) g218 (directPush (x:=rowData219) (by decide +kernel) g219 (directPush (x:=rowData220) (by decide +kernel) g220 (directPush (x:=rowData221) (by decide +kernel) g221 (directPush (x:=rowData222) (by decide +kernel) g222 (directPush (x:=rowData223) (by decide +kernel) g223 (directPush (x:=rowData224) (by decide +kernel) g224 (directPush (x:=rowData225) (by decide +kernel) g225 (directPush (x:=rowData226) (by decide +kernel) g226 (directPush (x:=rowData227) (by decide +kernel) g227 (directPush (x:=rowData228) (by decide +kernel) g228 (directPush (x:=rowData229) (by decide +kernel) g229 (directPush (x:=rowData230) (by decide +kernel) g230 (directPush (x:=rowData231) (by decide +kernel) g231 (directPush (x:=rowData232) (by decide +kernel) g232 (directPush (x:=rowData233) (by decide +kernel) g233 (directPush (x:=rowData234) (by decide +kernel) g234 (directPush (x:=rowData235) (by decide +kernel) g235 (directPush (x:=rowData236) (by decide +kernel) g236 (directPush (x:=rowData237) (by decide +kernel) g237 (directPush (x:=rowData238) (by decide +kernel) g238 (directPush (x:=rowData239) (by decide +kernel) g239 (directPush (x:=rowData240) (by decide +kernel) g240 (directPush (x:=rowData241) (by decide +kernel) g241 (directPush (x:=rowData242) (by decide +kernel) g242 (directPush (x:=rowData243) (by decide +kernel) g243 (directPush (x:=rowData244) (by decide +kernel) g244 (directPush (x:=rowData245) (by decide +kernel) g245 (directPush (x:=rowData246) (by decide +kernel) g246 (directPush (x:=rowData247) (by decide +kernel) g247 (directPush (x:=rowData248) (by decide +kernel) g248 (directPush (x:=rowData249) (by decide +kernel) g249 (directPush (x:=rowData250) (by decide +kernel) g250 (directPush (x:=rowData251) (by decide +kernel) g251 (directPush (x:=rowData252) (by decide +kernel) g252 (directPush (x:=rowData253) (by decide +kernel) g253 (directPush (x:=rowData254) (by decide +kernel) g254 (directPush (x:=rowData255) (by decide +kernel) g255 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g256 : Good s u256 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T0 55 (by decide) u256 g84 (by decide +kernel) (by decide +kernel)
theorem g257 : Good s u257 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 0 (by decide) u257 g85 (by decide +kernel) (by decide +kernel)
theorem g258 : Good s u258 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 30 (by decide) u258 g85 (by decide +kernel) (by decide +kernel)
theorem g259 : Good s u259 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 50 (by decide) u259 g86 (by decide +kernel) (by decide +kernel)
theorem g260 : Good s u260 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T1 55 (by decide) u260 g87 (by decide +kernel) (by decide +kernel)
theorem g261 : Good s u261 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T2 0 (by decide) u261 g88 (by decide +kernel) (by decide +kernel)
theorem g262 : Good s u262 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 5 (by decide) u262 g89 (by decide +kernel) (by decide +kernel)
theorem g263 : Good s u263 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 10 (by decide) u263 g90 (by decide +kernel) (by decide +kernel)
theorem g264 : Good s u264 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 15 (by decide) u264 g91 (by decide +kernel) (by decide +kernel)
theorem g265 : Good s u265 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 35 (by decide) u265 g91 (by decide +kernel) (by decide +kernel)
theorem g266 : Good s u266 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 20 (by decide) u266 g92 (by decide +kernel) (by decide +kernel)
theorem g267 : Good s u267 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 25 (by decide) u267 g93 (by decide +kernel) (by decide +kernel)
theorem g268 : Good s u268 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 30 (by decide) u268 g109 (by decide +kernel) (by decide +kernel)
theorem g269 : Good s u269 :=
  AffineQuick.move hs ready readyGate8 u269 g37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g270 : Good s u270 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 35 (by decide) u270 g94 (by decide +kernel) (by decide +kernel)
theorem g271 : Good s u271 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 40 (by decide) u271 g95 (by decide +kernel) (by decide +kernel)
theorem g272 : Good s u272 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 45 (by decide) u272 g96 (by decide +kernel) (by decide +kernel)
theorem g273 : Good s u273 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 40 (by decide) u273 g96 (by decide +kernel) (by decide +kernel)
theorem g274 : Good s u274 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 50 (by decide) u274 g97 (by decide +kernel) (by decide +kernel)
theorem g275 : Good s u275 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T1 55 (by decide) u275 g98 (by decide +kernel) (by decide +kernel)
theorem g276 : Good s u276 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 0 (by decide) u276 g99 (by decide +kernel) (by decide +kernel)
theorem g277 : Good s u277 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 45 (by decide) u277 g100 (by decide +kernel) (by decide +kernel)
theorem g278 : Good s u278 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 0 (by decide) u278 g52 (by decide +kernel) (by decide +kernel)
theorem g279 : Good s u279 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 5 (by decide) u279 g52 (by decide +kernel) (by decide +kernel)
theorem g280 : Good s u280 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 0 (by decide) u280 g52 (by decide +kernel) (by decide +kernel)
theorem g281 : Good s u281 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 50 (by decide) u281 g101 (by decide +kernel) (by decide +kernel)
theorem g282 : Good s u282 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 5 (by decide) u282 g110 (by decide +kernel) (by decide +kernel)
theorem g283 : Good s u283 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T0 55 (by decide) u283 g110 (by decide +kernel) (by decide +kernel)
theorem g284 : Good s u284 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 0 (by decide) u284 g126 (by decide +kernel) (by decide +kernel)
theorem g285 : Good s u285 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 5 (by decide) u285 g127 (by decide +kernel) (by decide +kernel)
theorem g286 : Good s u286 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 10 (by decide) u286 g128 (by decide +kernel) (by decide +kernel)
theorem g287 : Good s u287 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 10 (by decide) u287 g128 (by decide +kernel) (by decide +kernel)
theorem g288 : Good s u288 :=
  Short.verify (d:=stride) hs stream_ok u288 [(0x741f4ca76934476fae400000000000000387900a0000000000001ec00000000000,bundle0), (0x9b982c022006c0a064790454cdde75cd89bdf01875e724f0bb819b13be9d3d7cc940000000000000,bundle1), (0x12000004be6801d91c8147cba346339b88154073626b49c005a4858060200d901c0a5820005808,bundle2), (0x1242a1fbb5526caf2255e41e185a9b283780540ee200c3cc16102200a900e541d89c2b04cf3e804e,bundle3)] (Packet.join (Packet.add 19 g256 (Packet.add 9 g257 (Packet.add 13 g258 (Packet.add 4 g259 (Packet.add 18 g260 (Packet.add 2 g261 (Packet.add 17 g262 (Packet.add 11 g263 (Packet.add 27 g264 (Packet.add 10 g265 (Packet.add 14 g266 (Packet.add 16 g267 (partial_zero s))))))))))))) (Packet.join (Packet.add 14 g268 (Packet.add 21 g269 (Packet.add 13 g270 (Packet.add 20 g271 (Packet.add 12 g272 (Packet.add 1 g273 (Packet.add 30 g274 (Packet.add 1 g275 (Packet.add 15 g276 (Packet.add 6 g277 (Packet.add 4 g278 (Packet.add 21 g279 (partial_zero s))))))))))))) (Packet.add 29 g280 (Packet.add 23 g281 (Packet.add 2 g282 (Packet.add 17 g283 (Packet.add 9 g284 (Packet.add 21 g285 (Packet.add 27 g286 (Packet.add 14 g287 (partial_zero s))))))))))) (by decide +kernel)
theorem g289 : Good s u289 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 15 (by decide) u289 g132 (by decide +kernel) (by decide +kernel)
theorem g290 : Good s u290 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 20 (by decide) u290 g150 (by decide +kernel) (by decide +kernel)
theorem g291 : Good s u291 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T2 5 (by decide) u291 g85 (by decide +kernel) (by decide +kernel)
theorem g292 : Good s u292 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 25 (by decide) u292 g126 (by decide +kernel) (by decide +kernel)
theorem g293 : Good s u293 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 30 (by decide) u293 g140 (by decide +kernel) (by decide +kernel)
theorem g294 : Good s u294 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T2 10 (by decide) u294 g128 (by decide +kernel) (by decide +kernel)
theorem g295 : Good s u295 :=
  Short.verify (d:=stride) hs stream_ok u295 [(0x1953090bae6f6aa330cc0000000000000012fe02000000000000002400000000000,bundle0), (0x51e59901601c011016c805e46902c02871a9789e83657ecf50f0336d8e58578d1f54000000000000,bundle1), (0x38060002d6f776022774b91a38de1469e5ca1555ecf355f4c004a0ad01e0c9ed34481e1008299c10,bundle2), (0x6b240c00000281c83ea00000aa1bc1a038e03804ccc1cdb818c8300d8a80ed80b7455401a2088084,bundle3)] (Packet.join (Packet.join (Packet.add 23 g289 (Packet.add 29 g290 (Packet.add 15 g256 (Packet.add 18 g291 (Packet.add 12 g257 (Packet.add 14 g258 (Packet.add 27 g259 (Packet.add 26 g260 (Packet.add 22 g261 (Packet.add 28 g262 (Packet.add 18 g263 (Packet.add 17 g264 (partial_zero s))))))))))))) (Packet.add 4 g265 (Packet.add 28 g266 (Packet.add 27 g267 (Packet.add 5 g268 (Packet.add 17 g269 (Packet.add 3 g270 (Packet.add 8 g271 (Packet.add 11 g272 (Packet.add 19 g273 (Packet.add 15 g274 (Packet.add 6 g275 (Packet.add 21 g276 (partial_zero s)))))))))))))) (Packet.join (Packet.add 21 g277 (Packet.add 6 g278 (Packet.add 20 g279 (Packet.add 20 g280 (Packet.add 2 g281 (Packet.add 29 g282 (Packet.add 17 g283 (Packet.add 6 g292 (Packet.add 30 g284 (Packet.add 8 g285 (Packet.add 28 g293 (Packet.add 26 g294 (partial_zero s))))))))))))) (Packet.add 29 g286 (Packet.add 17 g287 (Packet.add 20 g288 (partial_zero s)))))) (by decide +kernel)
theorem g296 : Good s u296 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 35 (by decide) u296 g131 (by decide +kernel) (by decide +kernel)
theorem g297 : Good s u297 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 40 (by decide) u297 g101 (by decide +kernel) (by decide +kernel)
theorem g298 : Good s u298 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T2 15 (by decide) u298 g140 (by decide +kernel) (by decide +kernel)
theorem g299 : Good s u299 :=
  Short.verify (d:=stride) hs stream_ok u299 [(0x789ae0bc0a01400420000000000000002f6003a00000000000000000000000000,bundle0), (0x215c1881a03c4000468300120c0000000003d256e01b10d0028016d0000406800000000000000000,bundle1), (0x4844020e6f2078af82e6ee40daac9bb5d55cbadd20002c190280b7394eec0e0813a39817,bundle2), (0x36001814000000000000000b83a70380ce8017c98182834006220454057c4000626000000,bundle3)] (Packet.join (Packet.add 15 g296 (Packet.add 20 g289 (Packet.add 5 g290 (Packet.add 20 g257 (Packet.add 6 g258 (Packet.add 16 g266 (Packet.add 8 g267 (Packet.add 24 g268 (Packet.add 15 g269 (Packet.add 13 g274 (Packet.add 9 g275 (Packet.add 8 g276 (partial_zero s))))))))))))) (Packet.add 16 g297 (Packet.add 4 g292 (Packet.add 20 g284 (Packet.add 23 g285 (Packet.add 21 g298 (Packet.add 29 g293 (Packet.add 28 g294 (Packet.add 19 g286 (Packet.add 26 g287 (Packet.add 20 g288 (Packet.add 22 g295 (partial_zero s))))))))))))) (by decide +kernel)
theorem g300 : Good s u300 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 45 (by decide) u300 g187 (by decide +kernel) (by decide +kernel)
theorem g301 : Good s u301 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 15 (by decide) u301 g187 (by decide +kernel) (by decide +kernel)
theorem g302 : Good s u302 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 20 (by decide) u302 g105 (by decide +kernel) (by decide +kernel)
theorem g303 : Good s u303 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 50 (by decide) u303 g188 (by decide +kernel) (by decide +kernel)
theorem g304 : Good s u304 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 25 (by decide) u304 g188 (by decide +kernel) (by decide +kernel)
theorem g305 : Good s u305 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T2 55 (by decide) u305 g189 (by decide +kernel) (by decide +kernel)
theorem g306 : Good s u306 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 30 (by decide) u306 g189 (by decide +kernel) (by decide +kernel)
theorem g307 : Good s u307 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 35 (by decide) u307 g150 (by decide +kernel) (by decide +kernel)
theorem g308 : Good s u308 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 0 (by decide) u308 g190 (by decide +kernel) (by decide +kernel)
theorem g309 : Good s u309 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 40 (by decide) u309 g190 (by decide +kernel) (by decide +kernel)
theorem g310 : Good s u310 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 5 (by decide) u310 g250 (by decide +kernel) (by decide +kernel)
theorem g311 : Good s u311 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 5 (by decide) u311 g81 (by decide +kernel) (by decide +kernel)
theorem g312 : Good s u312 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 10 (by decide) u312 g311 (by decide +kernel) (by decide +kernel)
theorem g313 : Good s u313 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 5 (by decide) u313 g108 (by decide +kernel) (by decide +kernel)
theorem g314 : Good s u314 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 10 (by decide) u314 g108 (by decide +kernel) (by decide +kernel)
theorem g315 : Good s u315 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 10 (by decide) u315 g108 (by decide +kernel) (by decide +kernel)
theorem g316 : Good s u316 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 15 (by decide) u316 g193 (by decide +kernel) (by decide +kernel)
theorem g317 : Good s u317 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 45 (by decide) u317 g193 (by decide +kernel) (by decide +kernel)
theorem g318 : Good s u318 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 15 (by decide) u318 g82 (by decide +kernel) (by decide +kernel)
theorem g319 : Good s u319 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 15 (by decide) u319 g82 (by decide +kernel) (by decide +kernel)
noncomputable def grid4 : List ℕ := [rowData256, rowData257, rowData258, rowData259, rowData260, rowData261, rowData262, rowData263, rowData264, rowData265, rowData266, rowData267, rowData268, rowData269, rowData270, rowData271, rowData272, rowData273, rowData274, rowData275, rowData276, rowData277, rowData278, rowData279, rowData280, rowData281, rowData282, rowData283, rowData284, rowData285, rowData286, rowData287, rowData288, rowData289, rowData290, rowData291, rowData292, rowData293, rowData294, rowData295, rowData296, rowData297, rowData298, rowData299, rowData300, rowData301, rowData302, rowData303, rowData304, rowData305, rowData306, rowData307, rowData308, rowData309, rowData310, rowData311, rowData312, rowData313, rowData314, rowData315, rowData316, rowData317, rowData318, rowData319]
noncomputable def bundle4 : Short.Bucket s stream stride :=
  ⟨grid4,by decide +kernel,directPush (x:=rowData256) (by decide +kernel) g256 (directPush (x:=rowData257) (by decide +kernel) g257 (directPush (x:=rowData258) (by decide +kernel) g258 (directPush (x:=rowData259) (by decide +kernel) g259 (directPush (x:=rowData260) (by decide +kernel) g260 (directPush (x:=rowData261) (by decide +kernel) g261 (directPush (x:=rowData262) (by decide +kernel) g262 (directPush (x:=rowData263) (by decide +kernel) g263 (directPush (x:=rowData264) (by decide +kernel) g264 (directPush (x:=rowData265) (by decide +kernel) g265 (directPush (x:=rowData266) (by decide +kernel) g266 (directPush (x:=rowData267) (by decide +kernel) g267 (directPush (x:=rowData268) (by decide +kernel) g268 (directPush (x:=rowData269) (by decide +kernel) g269 (directPush (x:=rowData270) (by decide +kernel) g270 (directPush (x:=rowData271) (by decide +kernel) g271 (directPush (x:=rowData272) (by decide +kernel) g272 (directPush (x:=rowData273) (by decide +kernel) g273 (directPush (x:=rowData274) (by decide +kernel) g274 (directPush (x:=rowData275) (by decide +kernel) g275 (directPush (x:=rowData276) (by decide +kernel) g276 (directPush (x:=rowData277) (by decide +kernel) g277 (directPush (x:=rowData278) (by decide +kernel) g278 (directPush (x:=rowData279) (by decide +kernel) g279 (directPush (x:=rowData280) (by decide +kernel) g280 (directPush (x:=rowData281) (by decide +kernel) g281 (directPush (x:=rowData282) (by decide +kernel) g282 (directPush (x:=rowData283) (by decide +kernel) g283 (directPush (x:=rowData284) (by decide +kernel) g284 (directPush (x:=rowData285) (by decide +kernel) g285 (directPush (x:=rowData286) (by decide +kernel) g286 (directPush (x:=rowData287) (by decide +kernel) g287 (directPush (x:=rowData288) (by decide +kernel) g288 (directPush (x:=rowData289) (by decide +kernel) g289 (directPush (x:=rowData290) (by decide +kernel) g290 (directPush (x:=rowData291) (by decide +kernel) g291 (directPush (x:=rowData292) (by decide +kernel) g292 (directPush (x:=rowData293) (by decide +kernel) g293 (directPush (x:=rowData294) (by decide +kernel) g294 (directPush (x:=rowData295) (by decide +kernel) g295 (directPush (x:=rowData296) (by decide +kernel) g296 (directPush (x:=rowData297) (by decide +kernel) g297 (directPush (x:=rowData298) (by decide +kernel) g298 (directPush (x:=rowData299) (by decide +kernel) g299 (directPush (x:=rowData300) (by decide +kernel) g300 (directPush (x:=rowData301) (by decide +kernel) g301 (directPush (x:=rowData302) (by decide +kernel) g302 (directPush (x:=rowData303) (by decide +kernel) g303 (directPush (x:=rowData304) (by decide +kernel) g304 (directPush (x:=rowData305) (by decide +kernel) g305 (directPush (x:=rowData306) (by decide +kernel) g306 (directPush (x:=rowData307) (by decide +kernel) g307 (directPush (x:=rowData308) (by decide +kernel) g308 (directPush (x:=rowData309) (by decide +kernel) g309 (directPush (x:=rowData310) (by decide +kernel) g310 (directPush (x:=rowData311) (by decide +kernel) g311 (directPush (x:=rowData312) (by decide +kernel) g312 (directPush (x:=rowData313) (by decide +kernel) g313 (directPush (x:=rowData314) (by decide +kernel) g314 (directPush (x:=rowData315) (by decide +kernel) g315 (directPush (x:=rowData316) (by decide +kernel) g316 (directPush (x:=rowData317) (by decide +kernel) g317 (directPush (x:=rowData318) (by decide +kernel) g318 (directPush (x:=rowData319) (by decide +kernel) g319 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g320 : Good s u320 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 0 (by decide) u320 g46 (by decide +kernel) (by decide +kernel)
theorem g321 : Good s u321 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 20 (by decide) u321 g199 (by decide +kernel) (by decide +kernel)
theorem g322 : Good s u322 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 50 (by decide) u322 g199 (by decide +kernel) (by decide +kernel)
theorem g323 : Good s u323 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 25 (by decide) u323 g200 (by decide +kernel) (by decide +kernel)
theorem g324 : Good s u324 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T1 55 (by decide) u324 g200 (by decide +kernel) (by decide +kernel)
theorem g325 : Good s u325 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 30 (by decide) u325 g201 (by decide +kernel) (by decide +kernel)
theorem g326 : Good s u326 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 0 (by decide) u326 g201 (by decide +kernel) (by decide +kernel)
theorem g327 : Good s u327 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 5 (by decide) u327 g47 (by decide +kernel) (by decide +kernel)
theorem g328 : Good s u328 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 10 (by decide) u328 g92 (by decide +kernel) (by decide +kernel)
theorem g329 : Good s u329 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 15 (by decide) u329 g93 (by decide +kernel) (by decide +kernel)
theorem g330 : Good s u330 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 20 (by decide) u330 g93 (by decide +kernel) (by decide +kernel)
theorem g331 : Good s u331 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 20 (by decide) u331 g109 (by decide +kernel) (by decide +kernel)
theorem g332 : Good s u332 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 25 (by decide) u332 g109 (by decide +kernel) (by decide +kernel)
theorem g333 : Good s u333 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 20 (by decide) u333 g109 (by decide +kernel) (by decide +kernel)
theorem g334 : Good s u334 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 5 (by decide) u334 g156 (by decide +kernel) (by decide +kernel)
theorem g335 : Good s u335 :=
  AffineQuick.move hs ready readyGate7 u335 g37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g336 : Good s u336 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 25 (by decide) u336 g97 (by decide +kernel) (by decide +kernel)
theorem g337 : Good s u337 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 30 (by decide) u337 g98 (by decide +kernel) (by decide +kernel)
theorem g338 : Good s u338 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 30 (by decide) u338 g98 (by decide +kernel) (by decide +kernel)
theorem g339 : Good s u339 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 35 (by decide) u339 g99 (by decide +kernel) (by decide +kernel)
theorem g340 : Good s u340 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 35 (by decide) u340 g99 (by decide +kernel) (by decide +kernel)
theorem g341 : Good s u341 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 25 (by decide) u341 g99 (by decide +kernel) (by decide +kernel)
theorem g342 : Good s u342 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 10 (by decide) u342 g160 (by decide +kernel) (by decide +kernel)
theorem g343 : Good s u343 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 40 (by decide) u343 g124 (by decide +kernel) (by decide +kernel)
theorem g344 : Good s u344 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 45 (by decide) u344 g133 (by decide +kernel) (by decide +kernel)
theorem g345 : Good s u345 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 40 (by decide) u345 g133 (by decide +kernel) (by decide +kernel)
theorem g346 : Good s u346 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 50 (by decide) u346 g125 (by decide +kernel) (by decide +kernel)
theorem g347 : Good s u347 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 45 (by decide) u347 g125 (by decide +kernel) (by decide +kernel)
theorem g348 : Good s u348 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 30 (by decide) u348 g125 (by decide +kernel) (by decide +kernel)
theorem g349 : Good s u349 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 15 (by decide) u349 g164 (by decide +kernel) (by decide +kernel)
theorem g350 : Good s u350 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 10 (by decide) u350 g114 (by decide +kernel) (by decide +kernel)
theorem g351 : Good s u351 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 20 (by decide) u351 g168 (by decide +kernel) (by decide +kernel)
theorem g352 : Good s u352 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 25 (by decide) u352 g169 (by decide +kernel) (by decide +kernel)
theorem g353 : Good s u353 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 30 (by decide) u353 g170 (by decide +kernel) (by decide +kernel)
theorem g354 : Good s u354 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 15 (by decide) u354 g116 (by decide +kernel) (by decide +kernel)
theorem g355 : Good s u355 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 35 (by decide) u355 g172 (by decide +kernel) (by decide +kernel)
theorem g356 : Good s u356 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 20 (by decide) u356 g118 (by decide +kernel) (by decide +kernel)
theorem g357 : Good s u357 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 40 (by decide) u357 g174 (by decide +kernel) (by decide +kernel)
theorem g358 : Good s u358 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 45 (by decide) u358 g175 (by decide +kernel) (by decide +kernel)
theorem g359 : Good s u359 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 50 (by decide) u359 g176 (by decide +kernel) (by decide +kernel)
theorem g360 : Good s u360 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 25 (by decide) u360 g121 (by decide +kernel) (by decide +kernel)
theorem g361 : Good s u361 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T2 55 (by decide) u361 g177 (by decide +kernel) (by decide +kernel)
theorem g362 : Good s u362 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T3 0 (by decide) u362 g178 (by decide +kernel) (by decide +kernel)
theorem g363 : Good s u363 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T3 5 (by decide) u363 g179 (by decide +kernel) (by decide +kernel)
theorem g364 : Good s u364 :=
  AffineBundle.recover ready fiveMask_ok routeM1D6T0 30 (by decide) u364 g123 (by decide +kernel) (by decide +kernel)
theorem g365 : Good s u365 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T0 55 (by decide) u365 g130 (by decide +kernel) (by decide +kernel)
theorem g366 : Good s u366 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 50 (by decide) u366 g130 (by decide +kernel) (by decide +kernel)
theorem g367 : Good s u367 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 35 (by decide) u367 g130 (by decide +kernel) (by decide +kernel)
theorem g368 : Good s u368 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 0 (by decide) u368 g136 (by decide +kernel) (by decide +kernel)
theorem g369 : Good s u369 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T0 55 (by decide) u369 g136 (by decide +kernel) (by decide +kernel)
theorem g370 : Good s u370 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 40 (by decide) u370 g136 (by decide +kernel) (by decide +kernel)
theorem g371 : Good s u371 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 5 (by decide) u371 g138 (by decide +kernel) (by decide +kernel)
theorem g372 : Good s u372 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 0 (by decide) u372 g138 (by decide +kernel) (by decide +kernel)
theorem g373 : Good s u373 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 45 (by decide) u373 g138 (by decide +kernel) (by decide +kernel)
theorem g374 : Good s u374 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 10 (by decide) u374 g141 (by decide +kernel) (by decide +kernel)
theorem g375 : Good s u375 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 5 (by decide) u375 g141 (by decide +kernel) (by decide +kernel)
theorem g376 : Good s u376 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 50 (by decide) u376 g141 (by decide +kernel) (by decide +kernel)
theorem g377 : Good s u377 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 15 (by decide) u377 g143 (by decide +kernel) (by decide +kernel)
theorem g378 : Good s u378 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 10 (by decide) u378 g143 (by decide +kernel) (by decide +kernel)
theorem g379 : Good s u379 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T0 55 (by decide) u379 g143 (by decide +kernel) (by decide +kernel)
theorem g380 : Good s u380 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 20 (by decide) u380 g145 (by decide +kernel) (by decide +kernel)
theorem g381 : Good s u381 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 15 (by decide) u381 g145 (by decide +kernel) (by decide +kernel)
theorem g382 : Good s u382 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T1 0 (by decide) u382 g145 (by decide +kernel) (by decide +kernel)
theorem g383 : Good s u383 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 25 (by decide) u383 g147 (by decide +kernel) (by decide +kernel)
noncomputable def grid5 : List ℕ := [rowData320, rowData321, rowData322, rowData323, rowData324, rowData325, rowData326, rowData327, rowData328, rowData329, rowData330, rowData331, rowData332, rowData333, rowData334, rowData335, rowData336, rowData337, rowData338, rowData339, rowData340, rowData341, rowData342, rowData343, rowData344, rowData345, rowData346, rowData347, rowData348, rowData349, rowData350, rowData351, rowData352, rowData353, rowData354, rowData355, rowData356, rowData357, rowData358, rowData359, rowData360, rowData361, rowData362, rowData363, rowData364, rowData365, rowData366, rowData367, rowData368, rowData369, rowData370, rowData371, rowData372, rowData373, rowData374, rowData375, rowData376, rowData377, rowData378, rowData379, rowData380, rowData381, rowData382, rowData383]
noncomputable def bundle5 : Short.Bucket s stream stride :=
  ⟨grid5,by decide +kernel,directPush (x:=rowData320) (by decide +kernel) g320 (directPush (x:=rowData321) (by decide +kernel) g321 (directPush (x:=rowData322) (by decide +kernel) g322 (directPush (x:=rowData323) (by decide +kernel) g323 (directPush (x:=rowData324) (by decide +kernel) g324 (directPush (x:=rowData325) (by decide +kernel) g325 (directPush (x:=rowData326) (by decide +kernel) g326 (directPush (x:=rowData327) (by decide +kernel) g327 (directPush (x:=rowData328) (by decide +kernel) g328 (directPush (x:=rowData329) (by decide +kernel) g329 (directPush (x:=rowData330) (by decide +kernel) g330 (directPush (x:=rowData331) (by decide +kernel) g331 (directPush (x:=rowData332) (by decide +kernel) g332 (directPush (x:=rowData333) (by decide +kernel) g333 (directPush (x:=rowData334) (by decide +kernel) g334 (directPush (x:=rowData335) (by decide +kernel) g335 (directPush (x:=rowData336) (by decide +kernel) g336 (directPush (x:=rowData337) (by decide +kernel) g337 (directPush (x:=rowData338) (by decide +kernel) g338 (directPush (x:=rowData339) (by decide +kernel) g339 (directPush (x:=rowData340) (by decide +kernel) g340 (directPush (x:=rowData341) (by decide +kernel) g341 (directPush (x:=rowData342) (by decide +kernel) g342 (directPush (x:=rowData343) (by decide +kernel) g343 (directPush (x:=rowData344) (by decide +kernel) g344 (directPush (x:=rowData345) (by decide +kernel) g345 (directPush (x:=rowData346) (by decide +kernel) g346 (directPush (x:=rowData347) (by decide +kernel) g347 (directPush (x:=rowData348) (by decide +kernel) g348 (directPush (x:=rowData349) (by decide +kernel) g349 (directPush (x:=rowData350) (by decide +kernel) g350 (directPush (x:=rowData351) (by decide +kernel) g351 (directPush (x:=rowData352) (by decide +kernel) g352 (directPush (x:=rowData353) (by decide +kernel) g353 (directPush (x:=rowData354) (by decide +kernel) g354 (directPush (x:=rowData355) (by decide +kernel) g355 (directPush (x:=rowData356) (by decide +kernel) g356 (directPush (x:=rowData357) (by decide +kernel) g357 (directPush (x:=rowData358) (by decide +kernel) g358 (directPush (x:=rowData359) (by decide +kernel) g359 (directPush (x:=rowData360) (by decide +kernel) g360 (directPush (x:=rowData361) (by decide +kernel) g361 (directPush (x:=rowData362) (by decide +kernel) g362 (directPush (x:=rowData363) (by decide +kernel) g363 (directPush (x:=rowData364) (by decide +kernel) g364 (directPush (x:=rowData365) (by decide +kernel) g365 (directPush (x:=rowData366) (by decide +kernel) g366 (directPush (x:=rowData367) (by decide +kernel) g367 (directPush (x:=rowData368) (by decide +kernel) g368 (directPush (x:=rowData369) (by decide +kernel) g369 (directPush (x:=rowData370) (by decide +kernel) g370 (directPush (x:=rowData371) (by decide +kernel) g371 (directPush (x:=rowData372) (by decide +kernel) g372 (directPush (x:=rowData373) (by decide +kernel) g373 (directPush (x:=rowData374) (by decide +kernel) g374 (directPush (x:=rowData375) (by decide +kernel) g375 (directPush (x:=rowData376) (by decide +kernel) g376 (directPush (x:=rowData377) (by decide +kernel) g377 (directPush (x:=rowData378) (by decide +kernel) g378 (directPush (x:=rowData379) (by decide +kernel) g379 (directPush (x:=rowData380) (by decide +kernel) g380 (directPush (x:=rowData381) (by decide +kernel) g381 (directPush (x:=rowData382) (by decide +kernel) g382 (directPush (x:=rowData383) (by decide +kernel) g383 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g384 : Good s u384 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 20 (by decide) u384 g147 (by decide +kernel) (by decide +kernel)
theorem g385 : Good s u385 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T1 5 (by decide) u385 g147 (by decide +kernel) (by decide +kernel)
theorem g386 : Good s u386 :=
  AffineBundle.recover ready fiveMask_ok routeM1D3T1 30 (by decide) u386 g155 (by decide +kernel) (by decide +kernel)
theorem g387 : Good s u387 :=
  AffineBundle.recover ready fiveMask_ok routeM1D4T1 25 (by decide) u387 g155 (by decide +kernel) (by decide +kernel)
theorem g388 : Good s u388 :=
  AffineBundle.recover ready fiveMask_ok routeM1D5T1 10 (by decide) u388 g155 (by decide +kernel) (by decide +kernel)
theorem g389 : Good s u389 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 35 (by decide) u389 g288 (by decide +kernel) (by decide +kernel)
theorem g390 : Good s u390 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T3 10 (by decide) u390 g288 (by decide +kernel) (by decide +kernel)
theorem g391 : Good s u391 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 40 (by decide) u391 g295 (by decide +kernel) (by decide +kernel)
theorem g392 : Good s u392 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T3 15 (by decide) u392 g295 (by decide +kernel) (by decide +kernel)
theorem g393 : Good s u393 :=
  AffineBundle.recover ready fiveMask_ok routeM1D0T2 20 (by decide) u393 g299 (by decide +kernel) (by decide +kernel)
theorem g394 : Good s u394 :=
  AffineBundle.recover ready fiveMask_ok routeM1D1T3 45 (by decide) u394 g299 (by decide +kernel) (by decide +kernel)
theorem g395 : Good s u395 :=
  AffineBundle.recover ready fiveMask_ok routeM1D2T3 20 (by decide) u395 g299 (by decide +kernel) (by decide +kernel)
theorem g396 : Good s u396 :=
  Short.verify (d:=stride) hs stream_ok u396 [(0x101206828000000d70000000000000003de002a00000000000000000000000000,bundle0), (0xdacf7183c0ae814055a8003034812000000f40800034500018800000657804800000000000000000,bundle1), (0xd8759a73a6c71806935223635e6f74c50b53a287430bda7ba004d80a02e01818004809c82cc2b809,bundle2), (0x1404c0000000000000000000000a0013034007840306c00d03a0060000641ec62b012c1c792b4,bundle3), (0xa9dd22c5d6ab6c89b85d0bcac58000b8000000130000000000000000000000000000000000000000,bundle4), (0x90f88ed4946b9329c9b5aa9581410611c5274162a884dadd3d15468f72072e6aa51d939ae7710ebc,bundle5)] (Packet.add 16 g384 (Packet.add 24 g385 (Packet.add 19 g386 (Packet.add 22 g387 (Packet.add 17 g388 (Packet.add 26 g389 (Packet.add 6 g390 (Packet.add 25 g391 (Packet.add 23 g392 (Packet.add 14 g393 (Packet.add 14 g394 (Packet.add 23 g395 (partial_zero s))))))))))))) (by decide +kernel)
noncomputable def rowData397 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 171)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u397 : ℕ := Short.expand stream stride rowData397
noncomputable def rowData398 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 173)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u398 : ℕ := Short.expand stream stride rowData398
noncomputable def rowData399 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u399 : ℕ := Short.expand stream stride rowData399
noncomputable def rowData400 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xc03200704000000ed800000000000000102002800000000000000000000000000,0), (0xee6ec202a00981303322003bea812000000ce6a0001fb0001380000021d901c00000000000000000,1), (0x285e60ee5a3eec0729301190f7938d20cb636311952141580005b00a8260480800300a383d20b003,2), (0x803000000000000000000000000800a060006c005034006034004c000001a2724a2f411dacb0,3), (0xb22fa9f25c935eb0fa29419308000090000000190000000000000000000000000000000000000000,4), (0xca10b453d33aa875dbddbacef8895d4d76cf4ea69b259a1e4f80ed25b8f1018f96e17733e23a2c3a,5), (0x5e758aca1701a943b783,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u400 : ℕ := Short.expand stream stride rowData400
noncomputable def rowData401 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 192)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u401 : ℕ := Short.expand stream stride rowData401
noncomputable def rowData402 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u402 : ℕ := Short.expand stream stride rowData402
noncomputable def rowData403 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xd022042fa000000b04000000000000002de001a00000000000000000000000000,0), (0xd2fbbd0300d581706fc0002e44036000000b9a200035d00008400000522802400000000000000000,1), (0x727be43e2a982402067ba0a29e52dce0203dfbb87af7686300044c090140a80200000d50100ad808,2), (0x12074000000000000000000000010010034002840d02c00b83c0068000181e16de3a9011bc2cd,3), (0x954cb1096be0a4e3f43b998608000280000001b0000000000000000000000000000000000000000,4), (0x56373eae3555aa6ad70b00f8511e6aab732f1d5ae26b4c04c0ccf4d795b50661db0f0e00843e91b4,5), (0x64d20777bf1439040029625a,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u403 : ℕ := Short.expand stream stride rowData403
noncomputable def rowData404 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 37)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u404 : ℕ := Short.expand stream stride rowData404
noncomputable def rowData405 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x6aa00f000b0000000000000000000000206034c03900a0000002c000000000000000000000000000,0), (0x16908287001c0,1), (0x140000000000000000000000000,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u405 : ℕ := Short.expand stream stride rowData405
noncomputable def rowData406 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 161)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u406 : ℕ := Short.expand stream stride rowData406
noncomputable def rowData407 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 154)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u407 : ℕ := Short.expand stream stride rowData407
noncomputable def rowData408 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 165)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u408 : ℕ := Short.expand stream stride rowData408
noncomputable def rowData409 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u409 : ℕ := Short.expand stream stride rowData409
noncomputable def rowData410 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x1810078080000008c800000000000000126003a00000000000000000000000000,0), (0x9dc8e880e0edc040744c001ad40100000003af000004b0000be00000176b04000000000000000000,1), (0xc67c5249973b4e005387e75332ad40abc14bcc93ca8824096002aa0b8220001a00300d802550d813,2), (0x402800000000000000000000001015b070146c40e62c00a016003000020065afbc9ec1219fa4,3), (0xed1300d937ebeee5266cc8c3598000e80000001a3812500000000000000000000000000000000000,4), (0x674d72d5b05c707911ca84392345d1adb2c6677300a8f3128ed6320038c3a16090f45e56d519b7b2,5), (0x3422d40098009069a8bd93695804540e3,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u410 : ℕ := Short.expand stream stride rowData410
noncomputable def rowData411 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 153)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u411 : ℕ := Short.expand stream stride rowData411
noncomputable def rowData412 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u412 : ℕ := Short.expand stream stride rowData412
noncomputable def rowData413 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xc0220e030000000d3c000000000000000a5002600000000000000000000000000,0), (0x6f3ad983c09e8140625c002b088220000006c1c00036e0000468000078e400c00000000000000000,1), (0xa6b3ec3ef9e3de0a9022041aa10341c92c5b2df295d309eba007440202c0583600301dd02e234811,2), (0x1807400000000000000000000006024a04c041d80958800280400480001c052126da9c0f92e78,3), (0x9eee3322ee9f1d6edeaad48c260000180000000fd822600000000000000000000000000000000000,4), (0x7ababec241be2f46e2d5b0f10b104962335ac4f5b8219b920df344c6dafb77a88cf031e9fa9ac26f,5), (0x164e80432c007800c064cc06ae43ec00d0f8c,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u413 : ℕ := Short.expand stream stride rowData413
noncomputable def rowData414 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 186)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u414 : ℕ := Short.expand stream stride rowData414
noncomputable def rowData415 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u415 : ℕ := Short.expand stream stride rowData415
noncomputable def rowData416 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x283a0ac3a00000058800000000000000242001600000000000000000000000000,0), (0x8b1f75814065c1403cc800275780e00000083140002b20001460000055c706c00000000000000000,1), (0x6259ead938f7520b91c1ba64701ef9572c2a24f42143eceae005d0088280083a0010137837012017,2), (0x1702c00000000000000000000002831a00c1129c0026800903c00440006c08a70b4658126e0f8,3), (0x959aa0caba71ef070ce55bec320000680000000db806c00000000000000000000000000000000000,4), (0x5f083440655d554b4e9af31a560886052faa6ea8598805f1cf15933c499b4819e7e3834e4d6cf966,5), (0x88dee0240d63400a032d04af4f2da6d741d836a7,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u416 : ℕ := Short.expand stream stride rowData416
noncomputable def rowData417 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 149)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u417 : ℕ := Short.expand stream stride rowData417
noncomputable def rowData418 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u418 : ℕ := Short.expand stream stride rowData418
noncomputable def rowData419 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x80300776e00000070c0000000000000034a002000000000000000000000000000,0), (0x8ad42502606100e0449900043581a000000482c0002f40000ee80000423304400000000000000000,1), (0x65ede966fdd1680131e0b92d9129d834e517d3841ea76265400676080020202c000003802e0a1414,2), (0xe05800000000000000000000001836207819d701b270005010002c0003c18664435bc133cd61,3), (0xab67d79719c0e458836d837d190000180000000f9002400000000000000000000000000000000000,4), (0x5ce297b52e836b94169e77097c7a36b494f5403e7b28639f501ac4d8577a63e3b5b5cac9dd0c8a8c,5), (0x1f0304f4068c1721c001036d01aed39f58a3007aaab7,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u419 : ℕ := Short.expand stream stride rowData419
noncomputable def rowData420 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 149)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u420 : ℕ := Short.expand stream stride rowData420
noncomputable def rowData421 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 119)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u421 : ℕ := Short.expand stream stride rowData421
noncomputable def rowData422 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 131)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u422 : ℕ := Short.expand stream stride rowData422
noncomputable def rowData423 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 132)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u423 : ℕ := Short.expand stream stride rowData423
noncomputable def rowData424 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 114)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u424 : ℕ := Short.expand stream stride rowData424
noncomputable def rowData425 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 424)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u425 : ℕ := Short.expand stream stride rowData425
noncomputable def rowData426 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 142)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u426 : ℕ := Short.expand stream stride rowData426
noncomputable def rowData427 : ℕ := by
  run_tac
    let v := proposeShift gatePath10 (← compressedRaw 405)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u427 : ℕ := Short.expand stream stride rowData427
noncomputable def rowData428 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x80d6f536d72018045c0000000000000023ab00c00000000000000000000000000,0), (0x3ad16f01e0cf81c012a4002201836e00000a7529a8283bf0128d60d280ad03400000000000000000,1), (0x902a00000d515e0bdd890a56f891919a36576f6975504405200177b602a0450071481b40281b9c01,2), (0xf00000330003414201c000000000009802401c1b734116440e98380b6e6032413820000176000000,3), (0x4000004c009d419375bdedd5b92a5b000000000b432200000a203d9000e0042d9,4), (0xafc092f52002e000000e0000700000000000000000000000000000,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u428 : ℕ := Short.expand stream stride rowData428
noncomputable def rowData429 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u429 : ℕ := Short.expand stream stride rowData429
noncomputable def rowData430 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xa0080b804000000ea400000000000000123003c00000000000000000000000000,0), (0x54cded0220f641505402002962008000000f5fa000153000157000004bb502000000000000000000,1), (0x671f212772ad0605b1dbc84478987e868a68da6d4e77d5e080017409810080060070066005a80405,2), (0x2014000000000000000000000070012074003f01604400f01c00180001c03ad7cecf4098cfc2,3), (0xf2a8882e9bf5f672d326e461a00000d0000000090000000000000000000000000000000000000000,4), (0xd22a92e9c6eac9cac0797010f3f55201e7ccebb9f07cd4f1fe79414f58b604946820392f4b8cdbc9,5), (0x1b90000000000700130018006800000004000901f5123e865d4085d10e,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u430 : ℕ := Short.expand stream stride rowData430
noncomputable def rowData431 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u431 : ℕ := Short.expand stream stride rowData431
noncomputable def rowData432 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x60000000000000000260000000000000000000000000000000,0), (0x7d689000e0004080765a0010000000000008ae600028d00000000000000000000000000000000000,1), (0x14e00ec0603c3d904d1078ee797e4e2856665eed66000000481e0501e00201ad02000541d,2), (0xd801c05000b800006c00b03800680004800000000000000000,3), (0xf0000000000001e0000000000000000000000000000000000000000,4), (0xe813d23996f23999f4dbc424cac730b0d2cf1000011ca65edc0dca2765bd001a645bc30000000000,5), (0x613040000000000380180024001000000002000603228f000604c0cdb856,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u432 : ℕ := Short.expand stream stride rowData432
noncomputable def rowData433 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u433 : ℕ := Short.expand stream stride rowData433
noncomputable def rowData434 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x9800019cc00000040c000000000000001a4001a00000000000000000000000000,0), (0xb877d18220128120742a002a1900a0000001d600001fa00005d00000342e06400000000000000000,1), (0xa9f3964c951d1003fb727d923a217098f44d38da351a44b1c001c80381c03802002009981573680c,2), (0xe02c000000000000000000000090007034000000003800780a0070000341b1670d894095f84f,3), (0x3b1e4021068f712aa470aafbe38000400000000a0000000000000000000000000000000000000000,4), (0x386311929381a34b846fe6618066c799d51e3f757f6a54045454f42f23cc035eb202f677a962be60,5), (0x374ec48b000000000060003002400180000000d001106c1568011000100541a,6)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u434 : ℕ := Short.expand stream stride rowData434
noncomputable def rowData435 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 164)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u435 : ℕ := Short.expand stream stride rowData435
noncomputable def rowData436 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 164)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u436 : ℕ := Short.expand stream stride rowData436
noncomputable def rowData437 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 164)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u437 : ℕ := Short.expand stream stride rowData437
noncomputable def rowData438 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 165)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u438 : ℕ := Short.expand stream stride rowData438
noncomputable def rowData439 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 166)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u439 : ℕ := Short.expand stream stride rowData439
noncomputable def rowData440 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 167)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u440 : ℕ := Short.expand stream stride rowData440
noncomputable def rowData441 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 167)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u441 : ℕ := Short.expand stream stride rowData441
noncomputable def rowData442 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 167)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u442 : ℕ := Short.expand stream stride rowData442
noncomputable def rowData443 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 168)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u443 : ℕ := Short.expand stream stride rowData443
noncomputable def rowData444 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 169)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u444 : ℕ := Short.expand stream stride rowData444
noncomputable def rowData445 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 170)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u445 : ℕ := Short.expand stream stride rowData445
noncomputable def rowData446 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 170)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u446 : ℕ := Short.expand stream stride rowData446
noncomputable def rowData447 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 170)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u447 : ℕ := Short.expand stream stride rowData447
noncomputable def rowData448 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 171)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u448 : ℕ := Short.expand stream stride rowData448
noncomputable def rowData449 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 172)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u449 : ℕ := Short.expand stream stride rowData449
noncomputable def rowData450 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 173)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u450 : ℕ := Short.expand stream stride rowData450
noncomputable def rowData451 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 173)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u451 : ℕ := Short.expand stream stride rowData451
noncomputable def rowData452 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 173)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u452 : ℕ := Short.expand stream stride rowData452
noncomputable def rowData453 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 174)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u453 : ℕ := Short.expand stream stride rowData453
noncomputable def rowData454 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 175)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u454 : ℕ := Short.expand stream stride rowData454
noncomputable def rowData455 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 176)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u455 : ℕ := Short.expand stream stride rowData455
noncomputable def rowData456 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 176)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u456 : ℕ := Short.expand stream stride rowData456
noncomputable def rowData457 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 176)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u457 : ℕ := Short.expand stream stride rowData457
noncomputable def rowData458 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 177)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u458 : ℕ := Short.expand stream stride rowData458
noncomputable def rowData459 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 178)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u459 : ℕ := Short.expand stream stride rowData459
noncomputable def rowData460 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 178)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u460 : ℕ := Short.expand stream stride rowData460
noncomputable def rowData461 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 179)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u461 : ℕ := Short.expand stream stride rowData461
noncomputable def rowData462 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 179)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u462 : ℕ := Short.expand stream stride rowData462
noncomputable def rowData463 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 179)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u463 : ℕ := Short.expand stream stride rowData463
noncomputable def rowData464 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 130)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u464 : ℕ := Short.expand stream stride rowData464
noncomputable def rowData465 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 136)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u465 : ℕ := Short.expand stream stride rowData465
noncomputable def rowData466 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 138)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u466 : ℕ := Short.expand stream stride rowData466
noncomputable def rowData467 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 141)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u467 : ℕ := Short.expand stream stride rowData467
noncomputable def rowData468 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 143)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u468 : ℕ := Short.expand stream stride rowData468
noncomputable def rowData469 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 145)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u469 : ℕ := Short.expand stream stride rowData469
noncomputable def rowData470 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 147)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u470 : ℕ := Short.expand stream stride rowData470
noncomputable def rowData471 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 155)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u471 : ℕ := Short.expand stream stride rowData471
noncomputable def rowData472 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 185)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u472 : ℕ := Short.expand stream stride rowData472
noncomputable def rowData473 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 185)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u473 : ℕ := Short.expand stream stride rowData473
noncomputable def rowData474 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 206)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u474 : ℕ := Short.expand stream stride rowData474
noncomputable def rowData475 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 206)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u475 : ℕ := Short.expand stream stride rowData475
noncomputable def rowData476 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 210)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u476 : ℕ := Short.expand stream stride rowData476
noncomputable def rowData477 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 210)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u477 : ℕ := Short.expand stream stride rowData477
noncomputable def rowData478 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 210)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u478 : ℕ := Short.expand stream stride rowData478
noncomputable def rowData479 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 213)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u479 : ℕ := Short.expand stream stride rowData479
noncomputable def rowData480 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 213)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u480 : ℕ := Short.expand stream stride rowData480
noncomputable def rowData481 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 215)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u481 : ℕ := Short.expand stream stride rowData481
noncomputable def rowData482 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 215)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u482 : ℕ := Short.expand stream stride rowData482
noncomputable def rowData483 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 215)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u483 : ℕ := Short.expand stream stride rowData483
noncomputable def rowData484 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 218)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u484 : ℕ := Short.expand stream stride rowData484
noncomputable def rowData485 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 218)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u485 : ℕ := Short.expand stream stride rowData485
noncomputable def rowData486 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 218)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u486 : ℕ := Short.expand stream stride rowData486
noncomputable def rowData487 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 223)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u487 : ℕ := Short.expand stream stride rowData487
noncomputable def rowData488 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 223)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u488 : ℕ := Short.expand stream stride rowData488
noncomputable def rowData489 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 223)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u489 : ℕ := Short.expand stream stride rowData489
noncomputable def rowData490 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 226)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u490 : ℕ := Short.expand stream stride rowData490
noncomputable def rowData491 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 226)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u491 : ℕ := Short.expand stream stride rowData491
noncomputable def rowData492 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u492 : ℕ := Short.expand stream stride rowData492
noncomputable def rowData493 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u493 : ℕ := Short.expand stream stride rowData493
noncomputable def rowData494 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u494 : ℕ := Short.expand stream stride rowData494
noncomputable def rowData495 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u495 : ℕ := Short.expand stream stride rowData495
noncomputable def rowData496 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u496 : ℕ := Short.expand stream stride rowData496
noncomputable def rowData497 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u497 : ℕ := Short.expand stream stride rowData497
noncomputable def rowData498 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u498 : ℕ := Short.expand stream stride rowData498
noncomputable def rowData499 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u499 : ℕ := Short.expand stream stride rowData499
noncomputable def rowData500 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 288)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u500 : ℕ := Short.expand stream stride rowData500
noncomputable def rowData501 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u501 : ℕ := Short.expand stream stride rowData501
noncomputable def rowData502 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u502 : ℕ := Short.expand stream stride rowData502
noncomputable def rowData503 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 295)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u503 : ℕ := Short.expand stream stride rowData503
noncomputable def rowData504 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u504 : ℕ := Short.expand stream stride rowData504
noncomputable def rowData505 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u505 : ℕ := Short.expand stream stride rowData505
noncomputable def rowData506 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 299)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u506 : ℕ := Short.expand stream stride rowData506
noncomputable def rowData507 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u507 : ℕ := Short.expand stream stride rowData507
noncomputable def rowData508 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u508 : ℕ := Short.expand stream stride rowData508
noncomputable def rowData509 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 434)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u509 : ℕ := Short.expand stream stride rowData509
noncomputable def rowData510 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x14101a00781b06c10000000000000000000000000000000000000000000000000000000000000,1), (0x20000000e42a9f0942c25484a9100000000003000000000d8300582600200b000e002000,2), (0x1000c03800a000005400703800180000000000000000000000,3), (0x8000380000000b0000000000000000000000000000000000000000,4), (0x42576693476280dbb9f34b7630000e000120280002810d4517b80000000000000000000000000000,5), (0x3bd8209dec10468e18090381200000000002801a000e005c0000000e80080000c00000000037f0fc,6), (0x33ea0c625b1c31a161e5f6f4ced365fda48e4f49286315acd6051340714ab3c0d615ba699d8e08,7)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u510 : ℕ := Short.expand stream stride rowData510
noncomputable def rowData511 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 166)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u511 : ℕ := Short.expand stream stride rowData511
noncomputable def rowData512 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 169)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u512 : ℕ := Short.expand stream stride rowData512
noncomputable def rowData513 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 172)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u513 : ℕ := Short.expand stream stride rowData513
noncomputable def rowData514 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 175)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u514 : ℕ := Short.expand stream stride rowData514
noncomputable def rowData515 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 213)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u515 : ℕ := Short.expand stream stride rowData515
noncomputable def rowData516 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 226)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u516 : ℕ := Short.expand stream stride rowData516
noncomputable def rowData517 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 428)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u517 : ℕ := Short.expand stream stride rowData517
noncomputable def rowData518 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 432)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u518 : ℕ := Short.expand stream stride rowData518
noncomputable def rowData519 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x199b804001c1c07000000000000000000000000000000000000000000000000000000000000000,1), (0x3600000004c83f034c02e205c41e00000000005800000000b8260081a005412000e006000,2), (0x4800b078008800000000603600340003400000000000000000,3), (0x9000040000000120000000000000000000000000000000000000000,4), (0x11460c1b9c45869c8b51d68850000d0001e06c0006c1381bb2580000000000000000000000000000,5), (0x3c71711e38b89a2aa40300c0c000000000010007003200640000000680120001d0000000018c0263,6), (0x1b4164eb735b4b04f6ad9ebb7c23d148f9c159f3a6cd4f721b57b6f12e362e2a80ce1e7e93961bb0,7), (0x49786f703,8)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u519 : ℕ := Short.expand stream stride rowData519
noncomputable def rowData520 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 206)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u520 : ℕ := Short.expand stream stride rowData520
noncomputable def rowData521 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 430)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u521 : ℕ := Short.expand stream stride rowData521
noncomputable def rowData522 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x399880e00240501405000000000000000000000000000000000000000000000000000000000000,1), (0x32000000a65ef3e8c9ee0b7c16fd0000000000f000000000c02e0a81600340c0010002400,2), (0x4001905c00c000005400681800300006400000000000000000,3), (0xc800028000000060000000000000000000000000000000000000000,4), (0x5e897e8c72b828f71872b82ac0000a000040400004002038f3080000000000000000000000000000,5), (0x3aa2fa9d517d43ddc01d0600300000000001001d0024003c0000000e800a00009000000001e6221d,6), (0xe0c02975e008b928e576937812e70d83b2bd78c3898e0243412d3dacaea43b365a960ef56399336d,7), (0x22ec02a3e08fc,8)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u522 : ℕ := Short.expand stream stride rowData522
noncomputable def rowData523 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 185)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u523 : ℕ := Short.expand stream stride rowData523
noncomputable def rowData524 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 419)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u524 : ℕ := Short.expand stream stride rowData524
noncomputable def rowData525 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x19c801a00781b06c16000000000000000000000000000000000000000000000000000000000000,1), (0x3a0000008bdd1239ae9572aae54600000000004000000000080c0b8360054030018001400,2), (0xe001a07800b000002400102c006c0004400000000000000000,3), (0xc8000e00000000d0000000000000000000000000000000000000000,4), (0x3c047dbe719e685a338475751000150001b03c0003c17e81e6980000000000000000000000000000,5), (0xdb5231eda918f12b3c0f01f69000000000040015002e002800000005801c000170000000016a4175,6), (0x56011314fe89d4792fc5d062a96ee23294b7c093db41dc83302144c022334f882995accf7be5ab18,7), (0x5d1c06481a773a4a,8)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u525 : ℕ := Short.expand stream stride rowData525
noncomputable def rowData526 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 156)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u526 : ℕ := Short.expand stream stride rowData526
noncomputable def rowData527 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 156)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u527 : ℕ := Short.expand stream stride rowData527
noncomputable def rowData528 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 156)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u528 : ℕ := Short.expand stream stride rowData528
noncomputable def rowData529 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 336)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u529 : ℕ := Short.expand stream stride rowData529
noncomputable def rowData530 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 338)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u530 : ℕ := Short.expand stream stride rowData530
noncomputable def rowData531 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 339)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u531 : ℕ := Short.expand stream stride rowData531
noncomputable def rowData532 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 340)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u532 : ℕ := Short.expand stream stride rowData532
noncomputable def rowData533 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 341)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u533 : ℕ := Short.expand stream stride rowData533
noncomputable def rowData534 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 160)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u534 : ℕ := Short.expand stream stride rowData534
noncomputable def rowData535 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 160)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u535 : ℕ := Short.expand stream stride rowData535
noncomputable def rowData536 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 160)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u536 : ℕ := Short.expand stream stride rowData536
noncomputable def rowData537 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 343)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u537 : ℕ := Short.expand stream stride rowData537
noncomputable def rowData538 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 162)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u538 : ℕ := Short.expand stream stride rowData538
noncomputable def rowData539 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 344)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u539 : ℕ := Short.expand stream stride rowData539
noncomputable def rowData540 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 345)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u540 : ℕ := Short.expand stream stride rowData540
noncomputable def rowData541 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 163)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u541 : ℕ := Short.expand stream stride rowData541
noncomputable def rowData542 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 346)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u542 : ℕ := Short.expand stream stride rowData542
noncomputable def rowData543 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 347)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u543 : ℕ := Short.expand stream stride rowData543
noncomputable def rowData544 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 348)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u544 : ℕ := Short.expand stream stride rowData544
noncomputable def rowData545 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 166)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u545 : ℕ := Short.expand stream stride rowData545
noncomputable def rowData546 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 167)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u546 : ℕ := Short.expand stream stride rowData546
noncomputable def rowData547 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 356)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u547 : ℕ := Short.expand stream stride rowData547
noncomputable def rowData548 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 360)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u548 : ℕ := Short.expand stream stride rowData548
noncomputable def rowData549 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 364)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u549 : ℕ := Short.expand stream stride rowData549
noncomputable def rowData550 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 381)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u550 : ℕ := Short.expand stream stride rowData550
noncomputable def rowData551 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 382)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u551 : ℕ := Short.expand stream stride rowData551
noncomputable def rowData552 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 384)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u552 : ℕ := Short.expand stream stride rowData552
noncomputable def rowData553 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 385)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u553 : ℕ := Short.expand stream stride rowData553
noncomputable def rowData554 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 387)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u554 : ℕ := Short.expand stream stride rowData554
noncomputable def rowData555 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 388)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u555 : ℕ := Short.expand stream stride rowData555
noncomputable def rowData556 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 231)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u556 : ℕ := Short.expand stream stride rowData556
noncomputable def rowData557 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 434)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u557 : ℕ := Short.expand stream stride rowData557
noncomputable def rowData558 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0xa00000000000000900000000000000002e0000000000000000000000000000000,0), (0x982b0e01a004c1404c0b003000000000000a84c00007100000000000000000000000000000000000,1), (0x1e82c5200f231f443ce8292c2f6e29f18e08dc000c00000068020382c006c00e034001002,2), (0x3800b034002e00003c00800a00040002400000000000000000,3), (0xe000090000000180000000000000000000000000000000000000000,4), (0x9012fa9b4f06183f72d81a9af7f2275f5b6b6c507b2b5843700f9ebcd5f60031e531680000000000,5), (0xa2b65e0766e06f168816b75d300000000008000f0006003c0f044008800c0281ef00190000771e58,6), (0xa5810dae252db89251c36702f11aab8a57e3ad929c97b7d081dbc56cfa1b80359c458f3ceef68903,7), (0x3aacb0f3c90de80a0ef42324d781e3ee522ea16f9c20541a801e061a6a,8)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u558 : ℕ := Short.expand stream stride rowData558
noncomputable def rowData559 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 337)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u559 : ℕ := Short.expand stream stride rowData559
noncomputable def rowData560 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 386)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u560 : ℕ := Short.expand stream stride rowData560
noncomputable def rowData561 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 432)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u561 : ℕ := Short.expand stream stride rowData561
noncomputable def rowData562 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x680000000000000c8000000000000000000000000000000000000000000000000,0), (0x534fcc818002000072e700380000000000083000001d100000000000000000000000000000000000,1), (0xe93932071cfc851c908796212c698f49d1c157360000000a81c0f012007018b830006814,2), (0x80170400053c00048008834002c0003800000000000000000,3), (0xe0000b0000000030000000000000000000000000000000000000000,4), (0x1a614238f22e4cf7bf62e1854c0e598dc8409742e9e878a4cf6a3b1c39670039732ed10000000000,5), (0x150c138f899e830c1c0144ec900000000008001e001000001d00c0098012069b878013000071c10e,6), (0xa0000659d74a3b9f663915585f6e110a3aef6c0ea92b446d12764305274090796cbfd03bebc3b4de,7), (0x5dad41d2cc7798f3ef684f0bda23ce4eaee5a699dd75e80c6c0a0012c3db30,8)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u562 : ℕ := Short.expand stream stride rowData562
noncomputable def rowData563 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 301)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u563 : ℕ := Short.expand stream stride rowData563
noncomputable def rowData564 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 187)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u564 : ℕ := Short.expand stream stride rowData564
noncomputable def rowData565 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 302)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u565 : ℕ := Short.expand stream stride rowData565
noncomputable def rowData566 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 304)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u566 : ℕ := Short.expand stream stride rowData566
noncomputable def rowData567 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 188)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u567 : ℕ := Short.expand stream stride rowData567
noncomputable def rowData568 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 306)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u568 : ℕ := Short.expand stream stride rowData568
noncomputable def rowData569 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 189)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u569 : ℕ := Short.expand stream stride rowData569
noncomputable def rowData570 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 189)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u570 : ℕ := Short.expand stream stride rowData570
noncomputable def rowData571 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 307)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u571 : ℕ := Short.expand stream stride rowData571
noncomputable def rowData572 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 309)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u572 : ℕ := Short.expand stream stride rowData572
noncomputable def rowData573 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 190)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u573 : ℕ := Short.expand stream stride rowData573
noncomputable def rowData574 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 250)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u574 : ℕ := Short.expand stream stride rowData574
noncomputable def rowData575 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 250)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u575 : ℕ := Short.expand stream stride rowData575
noncomputable def rowData576 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 250)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u576 : ℕ := Short.expand stream stride rowData576
noncomputable def rowData577 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 311)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u577 : ℕ := Short.expand stream stride rowData577
noncomputable def rowData578 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 311)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u578 : ℕ := Short.expand stream stride rowData578
noncomputable def rowData579 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 252)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u579 : ℕ := Short.expand stream stride rowData579
noncomputable def rowData580 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 313)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u580 : ℕ := Short.expand stream stride rowData580
noncomputable def rowData581 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 313)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u581 : ℕ := Short.expand stream stride rowData581
noncomputable def rowData582 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 314)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u582 : ℕ := Short.expand stream stride rowData582
noncomputable def rowData583 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 314)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u583 : ℕ := Short.expand stream stride rowData583
noncomputable def rowData584 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 315)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u584 : ℕ := Short.expand stream stride rowData584
noncomputable def rowData585 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 315)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u585 : ℕ := Short.expand stream stride rowData585
noncomputable def rowData586 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u586 : ℕ := Short.expand stream stride rowData586
noncomputable def rowData587 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 586)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u587 : ℕ := Short.expand stream stride rowData587
noncomputable def rowData588 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 586)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u588 : ℕ := Short.expand stream stride rowData588
noncomputable def rowData589 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 318)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u589 : ℕ := Short.expand stream stride rowData589
noncomputable def rowData590 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 318)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u590 : ℕ := Short.expand stream stride rowData590
noncomputable def rowData591 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 319)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u591 : ℕ := Short.expand stream stride rowData591
noncomputable def rowData592 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 319)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u592 : ℕ := Short.expand stream stride rowData592
noncomputable def rowData593 : ℕ := by
  run_tac
    let v := proposeShift gatePath6 (← compressedRaw 82)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u593 : ℕ := Short.expand stream stride rowData593
noncomputable def rowData594 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 194)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u594 : ℕ := Short.expand stream stride rowData594
noncomputable def rowData595 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 195)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u595 : ℕ := Short.expand stream stride rowData595
noncomputable def rowData596 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 195)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u596 : ℕ := Short.expand stream stride rowData596
noncomputable def rowData597 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 196)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u597 : ℕ := Short.expand stream stride rowData597
noncomputable def rowData598 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 196)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u598 : ℕ := Short.expand stream stride rowData598
noncomputable def rowData599 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 196)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u599 : ℕ := Short.expand stream stride rowData599
noncomputable def rowData600 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 199)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u600 : ℕ := Short.expand stream stride rowData600
noncomputable def rowData601 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 324)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u601 : ℕ := Short.expand stream stride rowData601
noncomputable def rowData602 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 200)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u602 : ℕ := Short.expand stream stride rowData602
noncomputable def rowData603 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 200)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u603 : ℕ := Short.expand stream stride rowData603
noncomputable def rowData604 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 326)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u604 : ℕ := Short.expand stream stride rowData604
noncomputable def rowData605 : ℕ := by
  run_tac
    let v := proposeShift gatePath3 (← compressedRaw 201)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u605 : ℕ := Short.expand stream stride rowData605
noncomputable def rowData606 : ℕ := by
  run_tac
    let v := proposeShift gatePath4 (← compressedRaw 201)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u606 : ℕ := Short.expand stream stride rowData606
noncomputable def rowData607 : ℕ := by
  run_tac
    let v := proposeShift gatePath5 (← compressedRaw 201)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u607 : ℕ := Short.expand stream stride rowData607
noncomputable def rowData608 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 327)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u608 : ℕ := Short.expand stream stride rowData608
noncomputable def rowData609 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 327)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u609 : ℕ := Short.expand stream stride rowData609
noncomputable def rowData610 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 328)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u610 : ℕ := Short.expand stream stride rowData610
noncomputable def rowData611 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 330)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u611 : ℕ := Short.expand stream stride rowData611
noncomputable def rowData612 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 331)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u612 : ℕ := Short.expand stream stride rowData612
noncomputable def rowData613 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 332)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u613 : ℕ := Short.expand stream stride rowData613
noncomputable def rowData614 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 333)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u614 : ℕ := Short.expand stream stride rowData614
noncomputable def rowData615 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 354)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u615 : ℕ := Short.expand stream stride rowData615
noncomputable def rowData616 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 387)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u616 : ℕ := Short.expand stream stride rowData616
noncomputable def rowData617 : ℕ := by
  run_tac
    let v := proposeShift gatePath1 (← compressedRaw 388)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u617 : ℕ := Short.expand stream stride rowData617
noncomputable def rowData618 : ℕ := by
  run_tac
    let v := proposeShift gatePath2 (← compressedRaw 228)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u618 : ℕ := Short.expand stream stride rowData618
noncomputable def rowData619 : ℕ := by
  run_tac
    let v := proposeShift gatePath0 (← compressedRaw 434)
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u619 : ℕ := Short.expand stream stride rowData619
noncomputable def rowData620 : ℕ := by
  run_tac
    let v ← proposedRow compressedRaw [(0x300207360000000cc8000000000000002bb000c00000000000000000000000000,0), (0x89c4d880a05901d04d10001cd00300000009e7a00019e00010300000472604c00000000000000000,1), (0x9d0c2840523f74029a7eebf74519fb43deb64674397a52a420005e0603607832006002380acd481d,2), (0x1302400000000000000000000006801a0640025c0d0540090380068000601b5eb148bc00d0a42,3), (0x836206577bba673c5bbd1070200000800000001a0000000000000000000000000000000000000000,4), (0xf2d9a274f696a9abce71bf982ea8ce1652320785dac3151a90713852d20a0356c2d386cce1c1f16c,5), (0xa00ca6499d48198b9806aeeef00000000000800206b400281a05800c80170280e78018000127ca78,6), (0x8800f54b272559223e9d5134b919dbda5c28256e3871a370d6d90bbe78067d802051e0474a82bef0,7), (0xe10e6d6085d06fcde1c035c0f89e4b79ecb11e031a8fee65a1d4610b81c445600f0c03003b4ef68e,8), (0x8a29c9989c7dccb998e6108ea496f9b8e420a422a99275f5b819269,9)]
    Lean.Elab.Tactic.closeMainGoal `raw (Lean.mkRawNatLit v)
noncomputable def u620 : ℕ := Short.expand stream stride rowData620
private noncomputable def inboundM2D2T0 : ℕ := combine [u171, u173, u161, u154, u165, u153, u186, u149, u428, u434, u432, u430]
private noncomputable def outgoingM2D2T0 : ℕ := combine [u397, u398, u406, u407, u408, u411, u414, u417, u429, u509, u518, u521]
private theorem routeM2D2T0 : AffineBundle.Follows s 1024 inboundM2D2T0 outgoingM2D2T0 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D2T1 : ℕ := combine [u419, u336, u338, u339, u340, u341, u343, u162, u344, u345, u163, u346]
private noncomputable def outgoingM2D2T1 : ℕ := combine [u524, u529, u530, u531, u532, u533, u537, u538, u539, u540, u541, u542]
private theorem routeM2D2T1 : AffineBundle.Follows s 1024 inboundM2D2T1 outgoingM2D2T1 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D2T2 : ℕ := combine [u347, u348, u166, u167, u356, u360, u364, u381, u382, u384, u385, u387]
private noncomputable def outgoingM2D2T2 : ℕ := combine [u543, u544, u545, u546, u547, u548, u549, u550, u551, u552, u553, u554]
private theorem routeM2D2T2 : AffineBundle.Follows s 1024 inboundM2D2T2 outgoingM2D2T2 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D2T3 : ℕ := combine [u388, u231, u337, u386, u301, u302, u304, u306, u307, u309, u250, u311]
private noncomputable def outgoingM2D2T3 : ℕ := combine [u555, u556, u559, u560, u563, u565, u566, u568, u571, u572, u574, u577]
private theorem routeM2D2T3 : AffineBundle.Follows s 1024 inboundM2D2T3 outgoingM2D2T3 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D2T4 : ℕ := combine [u252, u313, u314, u315, u586, u318, u319, u324, u326, u327, u328, u330]
private noncomputable def outgoingM2D2T4 : ℕ := combine [u579, u581, u583, u585, u588, u590, u592, u601, u604, u609, u610, u611]
private theorem routeM2D2T4 : AffineBundle.Follows s 1024 inboundM2D2T4 outgoingM2D2T4 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D2T5 : ℕ := combine [u331, u332, u333, u354, u228]
private noncomputable def outgoingM2D2T5 : ℕ := combine [u612, u613, u614, u615, u618]
private theorem routeM2D2T5 : AffineBundle.Follows s 1024 inboundM2D2T5 outgoingM2D2T5 :=
  AffineBundle.follow readyGate2 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D0T0 : ℕ := combine [u295, u288, u37, u231, u228, u119, u131, u132, u114, u424, u428, u434]
private noncomputable def outgoingM2D0T0 : ℕ := combine [u399, u402, u404, u415, u418, u421, u422, u423, u424, u425, u433, u619]
private theorem routeM2D0T0 : AffineBundle.Follows s 1 inboundM2D0T0 outgoingM2D0T0 :=
  AffineBundle.follow readyGate0 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D1T0 : ℕ := combine [u192, u231, u228, u149, u142, u428, u434, u432, u313, u314, u315, u586]
private noncomputable def outgoingM2D1T0 : ℕ := combine [u401, u409, u412, u420, u426, u431, u557, u561, u580, u582, u584, u587]
private theorem routeM2D1T0 : AffineBundle.Follows s 32 inboundM2D1T0 outgoingM2D1T0 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D1T1 : ℕ := combine [u318, u319, u327, u387, u388]
private noncomputable def outgoingM2D1T1 : ℕ := combine [u589, u591, u608, u616, u617]
private theorem routeM2D1T1 : AffineBundle.Follows s 32 inboundM2D1T1 outgoingM2D1T1 :=
  AffineBundle.follow readyGate1 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D3T0 : ℕ := combine [u164, u165, u167, u168, u170, u171, u173, u174, u176, u177, u178, u179]
private noncomputable def outgoingM2D3T0 : ℕ := combine [u435, u438, u440, u443, u445, u448, u450, u453, u455, u458, u459, u461]
private theorem routeM2D3T0 : AffineBundle.Follows s 32768 inboundM2D3T0 outgoingM2D3T0 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D3T1 : ℕ := combine [u210, u215, u218, u223, u228, u231, u288, u295, u299, u166, u169, u172]
private noncomputable def outgoingM2D3T1 : ℕ := combine [u476, u481, u484, u487, u492, u495, u498, u501, u504, u511, u512, u513]
private theorem routeM2D3T1 : AffineBundle.Follows s 32768 inboundM2D3T1 outgoingM2D3T1 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D3T2 : ℕ := combine [u175, u213, u226, u428, u206, u185, u156, u160, u187, u188, u189, u190]
private noncomputable def outgoingM2D3T2 : ℕ := combine [u514, u515, u516, u517, u520, u523, u526, u534, u564, u567, u569, u573]
private theorem routeM2D3T2 : AffineBundle.Follows s 32768 inboundM2D3T2 outgoingM2D3T2 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D3T3 : ℕ := combine [u250, u311, u82, u194, u195, u196, u199, u200, u201]
private noncomputable def outgoingM2D3T3 : ℕ := combine [u575, u578, u586, u594, u595, u597, u600, u602, u605]
private theorem routeM2D3T3 : AffineBundle.Follows s 32768 inboundM2D3T3 outgoingM2D3T3 :=
  AffineBundle.follow readyGate3 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D4T0 : ℕ := combine [u164, u166, u167, u169, u170, u172, u173, u175, u176, u178, u179, u185]
private noncomputable def outgoingM2D4T0 : ℕ := combine [u436, u439, u441, u444, u446, u449, u451, u454, u456, u460, u462, u472]
private theorem routeM2D4T0 : AffineBundle.Follows s 1048576 inboundM2D4T0 outgoingM2D4T0 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D4T1 : ℕ := combine [u206, u210, u213, u215, u218, u223, u226, u228, u231, u288, u295, u299]
private noncomputable def outgoingM2D4T1 : ℕ := combine [u474, u477, u479, u482, u485, u488, u490, u493, u496, u499, u502, u505]
private theorem routeM2D4T1 : AffineBundle.Follows s 1048576 inboundM2D4T1 outgoingM2D4T1 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D4T2 : ℕ := combine [u428, u156, u160, u189, u250, u195, u196, u200, u201]
private noncomputable def outgoingM2D4T2 : ℕ := combine [u507, u527, u535, u570, u576, u596, u598, u603, u606]
private theorem routeM2D4T2 : AffineBundle.Follows s 1048576 inboundM2D4T2 outgoingM2D4T2 :=
  AffineBundle.follow readyGate4 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D5T0 : ℕ := combine [u164, u167, u170, u173, u176, u179, u185, u206, u210, u213, u215, u218]
private noncomputable def outgoingM2D5T0 : ℕ := combine [u437, u442, u447, u452, u457, u463, u473, u475, u478, u480, u483, u486]
private theorem routeM2D5T0 : AffineBundle.Follows s 33554432 inboundM2D5T0 outgoingM2D5T0 :=
  AffineBundle.follow readyGate5 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D5T1 : ℕ := combine [u223, u226, u228, u231, u288, u295, u299, u428, u156, u160, u196, u201]
private noncomputable def outgoingM2D5T1 : ℕ := combine [u489, u491, u494, u497, u500, u503, u506, u508, u528, u536, u599, u607]
private theorem routeM2D5T1 : AffineBundle.Follows s 33554432 inboundM2D5T1 outgoingM2D5T1 :=
  AffineBundle.follow readyGate5 (by decide +kernel) (by decide +kernel)
private noncomputable def inboundM2D6T0 : ℕ := combine [u130, u136, u138, u141, u143, u145, u147, u155, u82]
private noncomputable def outgoingM2D6T0 : ℕ := combine [u464, u465, u466, u467, u468, u469, u470, u471, u593]
private theorem routeM2D6T0 : AffineBundle.Follows s 1073741824 inboundM2D6T0 outgoingM2D6T0 :=
  AffineBundle.follow readyGate6 (by decide +kernel) (by decide +kernel)
theorem g397 : Good s u397 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 0 (by decide) u397 g171 (by decide +kernel) (by decide +kernel)
theorem g398 : Good s u398 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 5 (by decide) u398 g173 (by decide +kernel) (by decide +kernel)
theorem g399 : Good s u399 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 0 (by decide) u399 g295 (by decide +kernel) (by decide +kernel)
theorem g400 : Good s u400 :=
  Short.verify (d:=stride) hs stream_ok u400 [(0xc03200704000000ed800000000000000102002800000000000000000000000000,bundle0), (0xee6ec202a00981303322003bea812000000ce6a0001fb0001380000021d901c00000000000000000,bundle1), (0x285e60ee5a3eec0729301190f7938d20cb636311952141580005b00a8260480800300a383d20b003,bundle2), (0x803000000000000000000000000800a060006c005034006034004c000001a2724a2f411dacb0,bundle3), (0xb22fa9f25c935eb0fa29419308000090000000190000000000000000000000000000000000000000,bundle4), (0xca10b453d33aa875dbddbacef8895d4d76cf4ea69b259a1e4f80ed25b8f1018f96e17733e23a2c3a,bundle5)] (Packet.join (Packet.add 26 g397 (Packet.add 25 g398 (Packet.add 3 g384 (Packet.add 28 g385 (Packet.add 13 g386 (Packet.add 7 g387 (Packet.add 20 g388 (Packet.add 20 g389 (Packet.add 6 g390 (Packet.add 11 g399 (Packet.add 23 g392 (Packet.add 16 g393 (partial_zero s))))))))))))) (Packet.add 18 g394 (Packet.add 21 g395 (Packet.add 24 g396 (partial_zero s))))) (by decide +kernel)
theorem g401 : Good s u401 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 0 (by decide) u401 g192 (by decide +kernel) (by decide +kernel)
theorem g402 : Good s u402 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 5 (by decide) u402 g288 (by decide +kernel) (by decide +kernel)
theorem g403 : Good s u403 :=
  Short.verify (d:=stride) hs stream_ok u403 [(0xd022042fa000000b04000000000000002de001a00000000000000000000000000,bundle0), (0xd2fbbd0300d581706fc0002e44036000000b9a200035d00008400000522802400000000000000000,bundle1), (0x727be43e2a982402067ba0a29e52dce0203dfbb87af7686300044c090140a80200000d50100ad808,bundle2), (0x12074000000000000000000000010010034002840d02c00b83c0068000181e16de3a9011bc2cd,bundle3), (0x954cb1096be0a4e3f43b998608000280000001b0000000000000000000000000000000000000000,bundle4), (0x56373eae3555aa6ad70b00f8511e6aab732f1d5ae26b4c04c0ccf4d795b50661db0f0e00843e91b4,bundle5)] (Packet.join (Packet.add 6 g401 (Packet.add 27 g397 (Packet.add 29 g398 (Packet.add 26 g384 (Packet.add 18 g385 (Packet.add 24 g386 (Packet.add 18 g387 (Packet.add 2 g388 (Packet.add 25 g402 (Packet.add 16 g390 (Packet.add 25 g392 (Packet.add 1 g393 (partial_zero s))))))))))))) (Packet.add 5 g394 (Packet.add 30 g395 (Packet.add 27 g396 (Packet.add 18 g400 (partial_zero s)))))) (by decide +kernel)
theorem g404 : Good s u404 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 10 (by decide) u404 g37 (by decide +kernel) (by decide +kernel)
theorem g405 : Good s u405 :=
  Short.verify (d:=stride) hs stream_ok u405 [(0x6aa00f000b0000000000000000000000206034c03900a0000002c000000000000000000000000000,bundle0), (0x16908287001c0,bundle1)] (Packet.add 20 g404 (partial_zero s)) (by decide +kernel)
theorem g406 : Good s u406 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 10 (by decide) u406 g161 (by decide +kernel) (by decide +kernel)
theorem g407 : Good s u407 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 15 (by decide) u407 g154 (by decide +kernel) (by decide +kernel)
theorem g408 : Good s u408 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 20 (by decide) u408 g165 (by decide +kernel) (by decide +kernel)
theorem g409 : Good s u409 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 5 (by decide) u409 g231 (by decide +kernel) (by decide +kernel)
theorem g410 : Good s u410 :=
  Short.verify (d:=stride) hs stream_ok u410 [(0x1810078080000008c800000000000000126003a00000000000000000000000000,bundle0), (0x9dc8e880e0edc040744c001ad40100000003af000004b0000be00000176b04000000000000000000,bundle1), (0xc67c5249973b4e005387e75332ad40abc14bcc93ca8824096002aa0b8220001a00300d802550d813,bundle2), (0x402800000000000000000000001015b070146c40e62c00a016003000020065afbc9ec1219fa4,bundle3), (0xed1300d937ebeee5266cc8c3598000e80000001a3812500000000000000000000000000000000000,bundle4), (0x674d72d5b05c707911ca84392345d1adb2c6677300a8f3128ed6320038c3a16090f45e56d519b7b2,bundle5)] (Packet.join (Packet.add 21 g406 (Packet.add 5 g407 (Packet.add 2 g408 (Packet.add 13 g397 (Packet.add 26 g398 (Packet.add 3 g384 (Packet.add 7 g385 (Packet.add 16 g386 (Packet.add 10 g387 (Packet.add 4 g388 (Packet.add 26 g409 (Packet.add 22 g390 (partial_zero s))))))))))))) (Packet.add 18 g391 (Packet.add 22 g392 (Packet.add 9 g393 (Packet.add 22 g394 (Packet.add 23 g395 (Packet.add 8 g396 (Packet.add 9 g400 (Packet.add 19 g403 (partial_zero s)))))))))) (by decide +kernel)
theorem g411 : Good s u411 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 25 (by decide) u411 g153 (by decide +kernel) (by decide +kernel)
theorem g412 : Good s u412 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 10 (by decide) u412 g228 (by decide +kernel) (by decide +kernel)
theorem g413 : Good s u413 :=
  Short.verify (d:=stride) hs stream_ok u413 [(0xc0220e030000000d3c000000000000000a5002600000000000000000000000000,bundle0), (0x6f3ad983c09e8140625c002b088220000006c1c00036e0000468000078e400c00000000000000000,bundle1), (0xa6b3ec3ef9e3de0a9022041aa10341c92c5b2df295d309eba007440202c0583600301dd02e234811,bundle2), (0x1807400000000000000000000006024a04c041d80958800280400480001c052126da9c0f92e78,bundle3), (0x9eee3322ee9f1d6edeaad48c260000180000000fd822600000000000000000000000000000000000,bundle4), (0x7ababec241be2f46e2d5b0f10b104962335ac4f5b8219b920df344c6dafb77a88cf031e9fa9ac26f,bundle5)] (Packet.join (Packet.add 9 g411 (Packet.add 11 g406 (Packet.add 6 g407 (Packet.add 4 g408 (Packet.add 6 g397 (Packet.add 25 g398 (Packet.add 12 g384 (Packet.add 28 g385 (Packet.add 3 g386 (Packet.add 26 g387 (Packet.add 22 g412 (Packet.add 27 g390 (partial_zero s))))))))))))) (Packet.add 7 g391 (Packet.add 4 g392 (Packet.add 23 g393 (Packet.add 26 g394 (Packet.add 12 g396 (Packet.add 12 g400 (Packet.add 15 g403 (Packet.add 26 g410 (partial_zero s)))))))))) (by decide +kernel)
theorem g414 : Good s u414 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 30 (by decide) u414 g186 (by decide +kernel) (by decide +kernel)
theorem g415 : Good s u415 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 15 (by decide) u415 g231 (by decide +kernel) (by decide +kernel)
theorem g416 : Good s u416 :=
  Short.verify (d:=stride) hs stream_ok u416 [(0x283a0ac3a00000058800000000000000242001600000000000000000000000000,bundle0), (0x8b1f75814065c1403cc800275780e00000083140002b20001460000055c706c00000000000000000,bundle1), (0x6259ead938f7520b91c1ba64701ef9572c2a24f42143eceae005d0088280083a0010137837012017,bundle2), (0x1702c00000000000000000000002831a00c1129c0026800903c00440006c08a70b4658126e0f8,bundle3), (0x959aa0caba71ef070ce55bec320000680000000db806c00000000000000000000000000000000000,bundle4), (0x5f083440655d554b4e9af31a560886052faa6ea8598805f1cf15933c499b4819e7e3834e4d6cf966,bundle5)] (Packet.join (Packet.add 3 g414 (Packet.add 25 g401 (Packet.add 13 g406 (Packet.add 12 g407 (Packet.add 13 g408 (Packet.add 23 g397 (Packet.add 18 g398 (Packet.add 7 g384 (Packet.add 21 g385 (Packet.add 13 g386 (Packet.add 16 g387 (Packet.add 29 g388 (partial_zero s))))))))))))) (Packet.join (Packet.add 14 g412 (Packet.add 17 g415 (Packet.add 29 g390 (Packet.add 26 g391 (Packet.add 6 g392 (Packet.add 13 g393 (Packet.add 11 g394 (Packet.add 30 g395 (Packet.add 20 g396 (Packet.add 13 g400 (Packet.add 20 g403 (Packet.add 9 g410 (partial_zero s))))))))))))) (Packet.add 15 g413 (partial_zero s)))) (by decide +kernel)
theorem g417 : Good s u417 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 35 (by decide) u417 g149 (by decide +kernel) (by decide +kernel)
theorem g418 : Good s u418 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 20 (by decide) u418 g228 (by decide +kernel) (by decide +kernel)
theorem g419 : Good s u419 :=
  Short.verify (d:=stride) hs stream_ok u419 [(0x80300776e00000070c0000000000000034a002000000000000000000000000000,bundle0), (0x8ad42502606100e0449900043581a000000482c0002f40000ee80000423304400000000000000000,bundle1), (0x65ede966fdd1680131e0b92d9129d834e517d3841ea76265400676080020202c000003802e0a1414,bundle2), (0xe05800000000000000000000001836207819d701b270005010002c0003c18664435bc133cd61,bundle3), (0xab67d79719c0e458836d837d190000180000000f9002400000000000000000000000000000000000,bundle4), (0x5ce297b52e836b94169e77097c7a36b494f5403e7b28639f501ac4d8577a63e3b5b5cac9dd0c8a8c,bundle5)] (Packet.join (Packet.add 24 g417 (Packet.add 19 g414 (Packet.add 27 g401 (Packet.add 13 g411 (Packet.add 7 g406 (Packet.add 4 g407 (Packet.add 23 g408 (Packet.add 23 g397 (Packet.add 6 g398 (Packet.add 23 g384 (Packet.add 21 g385 (Packet.add 10 g386 (partial_zero s))))))))))))) (Packet.join (Packet.add 21 g387 (Packet.add 7 g388 (Packet.add 7 g418 (Packet.add 12 g390 (Packet.add 20 g391 (Packet.add 24 g392 (Packet.add 26 g393 (Packet.add 7 g394 (Packet.add 7 g395 (Packet.add 13 g396 (Packet.add 13 g400 (Packet.add 2 g403 (partial_zero s))))))))))))) (Packet.add 3 g410 (Packet.add 26 g413 (Packet.add 3 g416 (partial_zero s)))))) (by decide +kernel)
theorem g420 : Good s u420 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 15 (by decide) u420 g149 (by decide +kernel) (by decide +kernel)
theorem g421 : Good s u421 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 25 (by decide) u421 g119 (by decide +kernel) (by decide +kernel)
theorem g422 : Good s u422 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 30 (by decide) u422 g131 (by decide +kernel) (by decide +kernel)
theorem g423 : Good s u423 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 35 (by decide) u423 g132 (by decide +kernel) (by decide +kernel)
theorem g424 : Good s u424 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 40 (by decide) u424 g114 (by decide +kernel) (by decide +kernel)
theorem g425 : Good s u425 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 45 (by decide) u425 g424 (by decide +kernel) (by decide +kernel)
theorem g426 : Good s u426 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 20 (by decide) u426 g142 (by decide +kernel) (by decide +kernel)
theorem g427 : Good s u427 :=
  AffineQuick.move hs ready readyGate10 u427 g405 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem g428 : Good s u428 :=
  Short.verify (d:=stride) hs stream_ok u428 [(0x80d6f536d72018045c0000000000000023ab00c00000000000000000000000000,bundle0), (0x3ad16f01e0cf81c012a4002201836e00000a7529a8283bf0128d60d280ad03400000000000000000,bundle1), (0x902a00000d515e0bdd890a56f891919a36576f6975504405200177b602a0450071481b40281b9c01,bundle2), (0xf00000330003414201c000000000009802401c1b734116440e98380b6e6032413820000176000000,bundle3), (0x4000004c009d419375bdedd5b92a5b000000000b432200000a203d9000e0042d9,bundle4)] (Packet.add 18 g420 (Packet.add 23 g417 (Packet.add 26 g421 (Packet.add 11 g422 (Packet.add 18 g423 (Packet.add 28 g411 (Packet.add 30 g425 (Packet.add 14 g407 (Packet.add 11 g426 (Packet.add 1 g427 (partial_zero s))))))))))) (by decide +kernel)
theorem g429 : Good s u429 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 40 (by decide) u429 g428 (by decide +kernel) (by decide +kernel)
theorem g430 : Good s u430 :=
  Short.verify (d:=stride) hs stream_ok u430 [(0xa0080b804000000ea400000000000000123003c00000000000000000000000000,bundle0), (0x54cded0220f641505402002962008000000f5fa000153000157000004bb502000000000000000000,bundle1), (0x671f212772ad0605b1dbc84478987e868a68da6d4e77d5e080017409810080060070066005a80405,bundle2), (0x2014000000000000000000000070012074003f01604400f01c00180001c03ad7cecf4098cfc2,bundle3), (0xf2a8882e9bf5f672d326e461a00000d0000000090000000000000000000000000000000000000000,bundle4), (0xd22a92e9c6eac9cac0797010f3f55201e7ccebb9f07cd4f1fe79414f58b604946820392f4b8cdbc9,bundle5)] (Packet.join (Packet.add 26 g397 (Packet.add 7 g398 (Packet.add 14 g384 (Packet.add 8 g385 (Packet.add 20 g386 (Packet.add 11 g387 (Packet.add 8 g388 (Packet.add 21 g390 (Packet.add 11 g391 (Packet.add 6 g392 (Packet.add 20 g393 (Packet.add 15 g394 (partial_zero s))))))))))))) (Packet.add 4 g395 (Packet.add 17 g396 (Packet.add 9 g400 (Packet.add 8 g403 (Packet.add 26 g410 (Packet.add 12 g413 (Packet.add 19 g416 (Packet.add 14 g419 (Packet.add 25 g428 (Packet.add 13 g429 (partial_zero s)))))))))))) (by decide +kernel)
theorem g431 : Good s u431 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 25 (by decide) u431 g428 (by decide +kernel) (by decide +kernel)
theorem g432 : Good s u432 :=
  Short.verify (d:=stride) hs stream_ok u432 [(0x60000000000000000260000000000000000000000000000000,bundle0), (0x7d689000e0004080765a0010000000000008ae600028d00000000000000000000000000000000000,bundle1), (0x14e00ec0603c3d904d1078ee797e4e2856665eed66000000481e0501e00201ad02000541d,bundle2), (0xd801c05000b800006c00b03800680004800000000000000000,bundle3), (0xf0000000000001e0000000000000000000000000000000000000000,bundle4), (0xe813d23996f23999f4dbc424cac730b0d2cf1000011ca65edc0dca2765bd001a645bc30000000000,bundle5)] (Packet.join (Packet.add 17 g397 (Packet.add 12 g398 (Packet.add 22 g384 (Packet.add 2 g385 (Packet.add 14 g386 (Packet.add 27 g387 (Packet.add 12 g388 (Packet.add 19 g390 (Packet.add 6 g392 (Packet.add 30 g395 (Packet.add 8 g396 (Packet.add 6 g400 (partial_zero s))))))))))))) (Packet.add 4 g403 (Packet.add 4 g410 (Packet.add 18 g413 (Packet.add 24 g416 (Packet.add 7 g419 (Packet.add 4 g428 (Packet.add 12 g431 (Packet.add 24 g429 (Packet.add 4 g430 (partial_zero s))))))))))) (by decide +kernel)
theorem g433 : Good s u433 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 50 (by decide) u433 g428 (by decide +kernel) (by decide +kernel)
theorem g434 : Good s u434 :=
  Short.verify (d:=stride) hs stream_ok u434 [(0x9800019cc00000040c000000000000001a4001a00000000000000000000000000,bundle0), (0xb877d18220128120742a002a1900a0000001d600001fa00005d00000342e06400000000000000000,bundle1), (0xa9f3964c951d1003fb727d923a217098f44d38da351a44b1c001c80381c03802002009981573680c,bundle2), (0xe02c000000000000000000000090007034000000003800780a0070000341b1670d894095f84f,bundle3), (0x3b1e4021068f712aa470aafbe38000400000000a0000000000000000000000000000000000000000,bundle4), (0x386311929381a34b846fe6618066c799d51e3f757f6a54045454f42f23cc035eb202f677a962be60,bundle5)] (Packet.join (Packet.add 27 g398 (Packet.add 26 g384 (Packet.add 21 g386 (Packet.add 16 g388 (Packet.add 17 g392 (Packet.add 13 g395 (Packet.add 21 g396 (Packet.add 17 g400 (Packet.add 26 g403 (Packet.add 6 g410 (Packet.add 18 g413 (Packet.add 3 g416 (partial_zero s))))))))))))) (Packet.add 12 g419 (Packet.add 11 g428 (Packet.add 27 g433 (Packet.add 29 g431 (Packet.add 4 g429 (Packet.add 17 g430 (Packet.add 20 g432 (partial_zero s))))))))) (by decide +kernel)
theorem g435 : Good s u435 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 0 (by decide) u435 g164 (by decide +kernel) (by decide +kernel)
theorem g436 : Good s u436 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 0 (by decide) u436 g164 (by decide +kernel) (by decide +kernel)
theorem g437 : Good s u437 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 0 (by decide) u437 g164 (by decide +kernel) (by decide +kernel)
theorem g438 : Good s u438 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 5 (by decide) u438 g165 (by decide +kernel) (by decide +kernel)
theorem g439 : Good s u439 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 5 (by decide) u439 g166 (by decide +kernel) (by decide +kernel)
theorem g440 : Good s u440 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 10 (by decide) u440 g167 (by decide +kernel) (by decide +kernel)
theorem g441 : Good s u441 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 10 (by decide) u441 g167 (by decide +kernel) (by decide +kernel)
theorem g442 : Good s u442 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 5 (by decide) u442 g167 (by decide +kernel) (by decide +kernel)
theorem g443 : Good s u443 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 15 (by decide) u443 g168 (by decide +kernel) (by decide +kernel)
theorem g444 : Good s u444 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 15 (by decide) u444 g169 (by decide +kernel) (by decide +kernel)
theorem g445 : Good s u445 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 20 (by decide) u445 g170 (by decide +kernel) (by decide +kernel)
theorem g446 : Good s u446 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 20 (by decide) u446 g170 (by decide +kernel) (by decide +kernel)
theorem g447 : Good s u447 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 10 (by decide) u447 g170 (by decide +kernel) (by decide +kernel)
noncomputable def grid6 : List ℕ := [rowData384, rowData385, rowData386, rowData387, rowData388, rowData389, rowData390, rowData391, rowData392, rowData393, rowData394, rowData395, rowData396, rowData397, rowData398, rowData399, rowData400, rowData401, rowData402, rowData403, rowData404, rowData405, rowData406, rowData407, rowData408, rowData409, rowData410, rowData411, rowData412, rowData413, rowData414, rowData415, rowData416, rowData417, rowData418, rowData419, rowData420, rowData421, rowData422, rowData423, rowData424, rowData425, rowData426, rowData427, rowData428, rowData429, rowData430, rowData431, rowData432, rowData433, rowData434, rowData435, rowData436, rowData437, rowData438, rowData439, rowData440, rowData441, rowData442, rowData443, rowData444, rowData445, rowData446, rowData447]
noncomputable def bundle6 : Short.Bucket s stream stride :=
  ⟨grid6,by decide +kernel,directPush (x:=rowData384) (by decide +kernel) g384 (directPush (x:=rowData385) (by decide +kernel) g385 (directPush (x:=rowData386) (by decide +kernel) g386 (directPush (x:=rowData387) (by decide +kernel) g387 (directPush (x:=rowData388) (by decide +kernel) g388 (directPush (x:=rowData389) (by decide +kernel) g389 (directPush (x:=rowData390) (by decide +kernel) g390 (directPush (x:=rowData391) (by decide +kernel) g391 (directPush (x:=rowData392) (by decide +kernel) g392 (directPush (x:=rowData393) (by decide +kernel) g393 (directPush (x:=rowData394) (by decide +kernel) g394 (directPush (x:=rowData395) (by decide +kernel) g395 (directPush (x:=rowData396) (by decide +kernel) g396 (directPush (x:=rowData397) (by decide +kernel) g397 (directPush (x:=rowData398) (by decide +kernel) g398 (directPush (x:=rowData399) (by decide +kernel) g399 (directPush (x:=rowData400) (by decide +kernel) g400 (directPush (x:=rowData401) (by decide +kernel) g401 (directPush (x:=rowData402) (by decide +kernel) g402 (directPush (x:=rowData403) (by decide +kernel) g403 (directPush (x:=rowData404) (by decide +kernel) g404 (directPush (x:=rowData405) (by decide +kernel) g405 (directPush (x:=rowData406) (by decide +kernel) g406 (directPush (x:=rowData407) (by decide +kernel) g407 (directPush (x:=rowData408) (by decide +kernel) g408 (directPush (x:=rowData409) (by decide +kernel) g409 (directPush (x:=rowData410) (by decide +kernel) g410 (directPush (x:=rowData411) (by decide +kernel) g411 (directPush (x:=rowData412) (by decide +kernel) g412 (directPush (x:=rowData413) (by decide +kernel) g413 (directPush (x:=rowData414) (by decide +kernel) g414 (directPush (x:=rowData415) (by decide +kernel) g415 (directPush (x:=rowData416) (by decide +kernel) g416 (directPush (x:=rowData417) (by decide +kernel) g417 (directPush (x:=rowData418) (by decide +kernel) g418 (directPush (x:=rowData419) (by decide +kernel) g419 (directPush (x:=rowData420) (by decide +kernel) g420 (directPush (x:=rowData421) (by decide +kernel) g421 (directPush (x:=rowData422) (by decide +kernel) g422 (directPush (x:=rowData423) (by decide +kernel) g423 (directPush (x:=rowData424) (by decide +kernel) g424 (directPush (x:=rowData425) (by decide +kernel) g425 (directPush (x:=rowData426) (by decide +kernel) g426 (directPush (x:=rowData427) (by decide +kernel) g427 (directPush (x:=rowData428) (by decide +kernel) g428 (directPush (x:=rowData429) (by decide +kernel) g429 (directPush (x:=rowData430) (by decide +kernel) g430 (directPush (x:=rowData431) (by decide +kernel) g431 (directPush (x:=rowData432) (by decide +kernel) g432 (directPush (x:=rowData433) (by decide +kernel) g433 (directPush (x:=rowData434) (by decide +kernel) g434 (directPush (x:=rowData435) (by decide +kernel) g435 (directPush (x:=rowData436) (by decide +kernel) g436 (directPush (x:=rowData437) (by decide +kernel) g437 (directPush (x:=rowData438) (by decide +kernel) g438 (directPush (x:=rowData439) (by decide +kernel) g439 (directPush (x:=rowData440) (by decide +kernel) g440 (directPush (x:=rowData441) (by decide +kernel) g441 (directPush (x:=rowData442) (by decide +kernel) g442 (directPush (x:=rowData443) (by decide +kernel) g443 (directPush (x:=rowData444) (by decide +kernel) g444 (directPush (x:=rowData445) (by decide +kernel) g445 (directPush (x:=rowData446) (by decide +kernel) g446 (directPush (x:=rowData447) (by decide +kernel) g447 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g448 : Good s u448 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 25 (by decide) u448 g171 (by decide +kernel) (by decide +kernel)
theorem g449 : Good s u449 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 25 (by decide) u449 g172 (by decide +kernel) (by decide +kernel)
theorem g450 : Good s u450 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 30 (by decide) u450 g173 (by decide +kernel) (by decide +kernel)
theorem g451 : Good s u451 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 30 (by decide) u451 g173 (by decide +kernel) (by decide +kernel)
theorem g452 : Good s u452 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 15 (by decide) u452 g173 (by decide +kernel) (by decide +kernel)
theorem g453 : Good s u453 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 35 (by decide) u453 g174 (by decide +kernel) (by decide +kernel)
theorem g454 : Good s u454 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 35 (by decide) u454 g175 (by decide +kernel) (by decide +kernel)
theorem g455 : Good s u455 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 40 (by decide) u455 g176 (by decide +kernel) (by decide +kernel)
theorem g456 : Good s u456 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 40 (by decide) u456 g176 (by decide +kernel) (by decide +kernel)
theorem g457 : Good s u457 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 20 (by decide) u457 g176 (by decide +kernel) (by decide +kernel)
theorem g458 : Good s u458 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 45 (by decide) u458 g177 (by decide +kernel) (by decide +kernel)
theorem g459 : Good s u459 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 50 (by decide) u459 g178 (by decide +kernel) (by decide +kernel)
theorem g460 : Good s u460 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 45 (by decide) u460 g178 (by decide +kernel) (by decide +kernel)
theorem g461 : Good s u461 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T0 55 (by decide) u461 g179 (by decide +kernel) (by decide +kernel)
theorem g462 : Good s u462 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 50 (by decide) u462 g179 (by decide +kernel) (by decide +kernel)
theorem g463 : Good s u463 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 25 (by decide) u463 g179 (by decide +kernel) (by decide +kernel)
theorem g464 : Good s u464 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 0 (by decide) u464 g130 (by decide +kernel) (by decide +kernel)
theorem g465 : Good s u465 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 5 (by decide) u465 g136 (by decide +kernel) (by decide +kernel)
theorem g466 : Good s u466 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 10 (by decide) u466 g138 (by decide +kernel) (by decide +kernel)
theorem g467 : Good s u467 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 15 (by decide) u467 g141 (by decide +kernel) (by decide +kernel)
theorem g468 : Good s u468 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 20 (by decide) u468 g143 (by decide +kernel) (by decide +kernel)
theorem g469 : Good s u469 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 25 (by decide) u469 g145 (by decide +kernel) (by decide +kernel)
theorem g470 : Good s u470 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 30 (by decide) u470 g147 (by decide +kernel) (by decide +kernel)
theorem g471 : Good s u471 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 35 (by decide) u471 g155 (by decide +kernel) (by decide +kernel)
theorem g472 : Good s u472 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T0 55 (by decide) u472 g185 (by decide +kernel) (by decide +kernel)
theorem g473 : Good s u473 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 30 (by decide) u473 g185 (by decide +kernel) (by decide +kernel)
theorem g474 : Good s u474 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 0 (by decide) u474 g206 (by decide +kernel) (by decide +kernel)
theorem g475 : Good s u475 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 35 (by decide) u475 g206 (by decide +kernel) (by decide +kernel)
theorem g476 : Good s u476 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 0 (by decide) u476 g210 (by decide +kernel) (by decide +kernel)
theorem g477 : Good s u477 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 5 (by decide) u477 g210 (by decide +kernel) (by decide +kernel)
theorem g478 : Good s u478 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 40 (by decide) u478 g210 (by decide +kernel) (by decide +kernel)
theorem g479 : Good s u479 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 10 (by decide) u479 g213 (by decide +kernel) (by decide +kernel)
theorem g480 : Good s u480 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 45 (by decide) u480 g213 (by decide +kernel) (by decide +kernel)
theorem g481 : Good s u481 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 5 (by decide) u481 g215 (by decide +kernel) (by decide +kernel)
theorem g482 : Good s u482 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 15 (by decide) u482 g215 (by decide +kernel) (by decide +kernel)
theorem g483 : Good s u483 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 50 (by decide) u483 g215 (by decide +kernel) (by decide +kernel)
theorem g484 : Good s u484 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 10 (by decide) u484 g218 (by decide +kernel) (by decide +kernel)
theorem g485 : Good s u485 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 20 (by decide) u485 g218 (by decide +kernel) (by decide +kernel)
theorem g486 : Good s u486 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T0 55 (by decide) u486 g218 (by decide +kernel) (by decide +kernel)
theorem g487 : Good s u487 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 15 (by decide) u487 g223 (by decide +kernel) (by decide +kernel)
theorem g488 : Good s u488 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 25 (by decide) u488 g223 (by decide +kernel) (by decide +kernel)
theorem g489 : Good s u489 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 0 (by decide) u489 g223 (by decide +kernel) (by decide +kernel)
theorem g490 : Good s u490 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 30 (by decide) u490 g226 (by decide +kernel) (by decide +kernel)
theorem g491 : Good s u491 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 5 (by decide) u491 g226 (by decide +kernel) (by decide +kernel)
theorem g492 : Good s u492 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 20 (by decide) u492 g228 (by decide +kernel) (by decide +kernel)
theorem g493 : Good s u493 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 35 (by decide) u493 g228 (by decide +kernel) (by decide +kernel)
theorem g494 : Good s u494 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 10 (by decide) u494 g228 (by decide +kernel) (by decide +kernel)
theorem g495 : Good s u495 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 25 (by decide) u495 g231 (by decide +kernel) (by decide +kernel)
theorem g496 : Good s u496 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 40 (by decide) u496 g231 (by decide +kernel) (by decide +kernel)
theorem g497 : Good s u497 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 15 (by decide) u497 g231 (by decide +kernel) (by decide +kernel)
theorem g498 : Good s u498 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 30 (by decide) u498 g288 (by decide +kernel) (by decide +kernel)
theorem g499 : Good s u499 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 45 (by decide) u499 g288 (by decide +kernel) (by decide +kernel)
theorem g500 : Good s u500 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 20 (by decide) u500 g288 (by decide +kernel) (by decide +kernel)
theorem g501 : Good s u501 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 35 (by decide) u501 g295 (by decide +kernel) (by decide +kernel)
theorem g502 : Good s u502 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 50 (by decide) u502 g295 (by decide +kernel) (by decide +kernel)
theorem g503 : Good s u503 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 25 (by decide) u503 g295 (by decide +kernel) (by decide +kernel)
theorem g504 : Good s u504 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 40 (by decide) u504 g299 (by decide +kernel) (by decide +kernel)
theorem g505 : Good s u505 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T1 55 (by decide) u505 g299 (by decide +kernel) (by decide +kernel)
theorem g506 : Good s u506 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 30 (by decide) u506 g299 (by decide +kernel) (by decide +kernel)
theorem g507 : Good s u507 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 0 (by decide) u507 g428 (by decide +kernel) (by decide +kernel)
theorem g508 : Good s u508 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 35 (by decide) u508 g428 (by decide +kernel) (by decide +kernel)
theorem g509 : Good s u509 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 45 (by decide) u509 g434 (by decide +kernel) (by decide +kernel)
theorem g510 : Good s u510 :=
  Short.verify (d:=stride) hs stream_ok u510 [(0x14101a00781b06c10000000000000000000000000000000000000000000000000000000000000,bundle1), (0x20000000e42a9f0942c25484a9100000000003000000000d8300582600200b000e002000,bundle2), (0x1000c03800a000005400703800180000000000000000000000,bundle3), (0x8000380000000b0000000000000000000000000000000000000000,bundle4), (0x42576693476280dbb9f34b7630000e000120280002810d4517b80000000000000000000000000000,bundle5), (0x3bd8209dec10468e18090381200000000002801a000e005c0000000e80080000c00000000037f0fc,bundle6)] (Packet.join (Packet.join (Packet.add 8 g448 (Packet.add 16 g449 (Packet.add 3 g450 (Packet.add 27 g451 (Packet.add 25 g452 (Packet.add 20 g453 (Packet.add 9 g454 (Packet.add 23 g455 (Packet.add 21 g456 (Packet.add 16 g457 (Packet.add 21 g458 (Packet.add 1 g459 (partial_zero s))))))))))))) (Packet.join (Packet.add 28 g460 (Packet.add 25 g461 (Packet.add 10 g462 (Packet.add 9 g463 (Packet.add 17 g464 (Packet.add 3 g465 (Packet.add 16 g466 (Packet.add 6 g467 (Packet.add 17 g468 (Packet.add 2 g469 (Packet.add 24 g470 (Packet.add 26 g471 (partial_zero s))))))))))))) (Packet.add 12 g472 (Packet.add 13 g473 (Packet.add 5 g474 (Packet.add 6 g475 (Packet.add 6 g476 (Packet.add 20 g477 (Packet.add 4 g478 (Packet.add 9 g479 (Packet.add 15 g480 (Packet.add 18 g481 (Packet.add 3 g482 (Packet.add 9 g483 (partial_zero s))))))))))))))) (Packet.join (Packet.add 26 g484 (Packet.add 30 g485 (Packet.add 23 g486 (Packet.add 12 g487 (Packet.add 19 g488 (Packet.add 22 g489 (Packet.add 19 g490 (Packet.add 9 g491 (Packet.add 15 g492 (Packet.add 27 g493 (Packet.add 23 g494 (Packet.add 28 g495 (partial_zero s))))))))))))) (Packet.join (Packet.add 1 g496 (Packet.add 11 g497 (Packet.add 8 g498 (Packet.add 3 g499 (Packet.add 3 g500 (Packet.add 14 g501 (Packet.add 12 g502 (Packet.add 11 g503 (Packet.add 2 g504 (Packet.add 3 g505 (Packet.add 3 g506 (Packet.add 20 g507 (partial_zero s))))))))))))) (Packet.add 30 g508 (Packet.add 25 g509 (partial_zero s)))))) (by decide +kernel)
theorem g511 : Good s u511 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 45 (by decide) u511 g166 (by decide +kernel) (by decide +kernel)
noncomputable def grid7 : List ℕ := [rowData448, rowData449, rowData450, rowData451, rowData452, rowData453, rowData454, rowData455, rowData456, rowData457, rowData458, rowData459, rowData460, rowData461, rowData462, rowData463, rowData464, rowData465, rowData466, rowData467, rowData468, rowData469, rowData470, rowData471, rowData472, rowData473, rowData474, rowData475, rowData476, rowData477, rowData478, rowData479, rowData480, rowData481, rowData482, rowData483, rowData484, rowData485, rowData486, rowData487, rowData488, rowData489, rowData490, rowData491, rowData492, rowData493, rowData494, rowData495, rowData496, rowData497, rowData498, rowData499, rowData500, rowData501, rowData502, rowData503, rowData504, rowData505, rowData506, rowData507, rowData508, rowData509, rowData510, rowData511]
noncomputable def bundle7 : Short.Bucket s stream stride :=
  ⟨grid7,by decide +kernel,directPush (x:=rowData448) (by decide +kernel) g448 (directPush (x:=rowData449) (by decide +kernel) g449 (directPush (x:=rowData450) (by decide +kernel) g450 (directPush (x:=rowData451) (by decide +kernel) g451 (directPush (x:=rowData452) (by decide +kernel) g452 (directPush (x:=rowData453) (by decide +kernel) g453 (directPush (x:=rowData454) (by decide +kernel) g454 (directPush (x:=rowData455) (by decide +kernel) g455 (directPush (x:=rowData456) (by decide +kernel) g456 (directPush (x:=rowData457) (by decide +kernel) g457 (directPush (x:=rowData458) (by decide +kernel) g458 (directPush (x:=rowData459) (by decide +kernel) g459 (directPush (x:=rowData460) (by decide +kernel) g460 (directPush (x:=rowData461) (by decide +kernel) g461 (directPush (x:=rowData462) (by decide +kernel) g462 (directPush (x:=rowData463) (by decide +kernel) g463 (directPush (x:=rowData464) (by decide +kernel) g464 (directPush (x:=rowData465) (by decide +kernel) g465 (directPush (x:=rowData466) (by decide +kernel) g466 (directPush (x:=rowData467) (by decide +kernel) g467 (directPush (x:=rowData468) (by decide +kernel) g468 (directPush (x:=rowData469) (by decide +kernel) g469 (directPush (x:=rowData470) (by decide +kernel) g470 (directPush (x:=rowData471) (by decide +kernel) g471 (directPush (x:=rowData472) (by decide +kernel) g472 (directPush (x:=rowData473) (by decide +kernel) g473 (directPush (x:=rowData474) (by decide +kernel) g474 (directPush (x:=rowData475) (by decide +kernel) g475 (directPush (x:=rowData476) (by decide +kernel) g476 (directPush (x:=rowData477) (by decide +kernel) g477 (directPush (x:=rowData478) (by decide +kernel) g478 (directPush (x:=rowData479) (by decide +kernel) g479 (directPush (x:=rowData480) (by decide +kernel) g480 (directPush (x:=rowData481) (by decide +kernel) g481 (directPush (x:=rowData482) (by decide +kernel) g482 (directPush (x:=rowData483) (by decide +kernel) g483 (directPush (x:=rowData484) (by decide +kernel) g484 (directPush (x:=rowData485) (by decide +kernel) g485 (directPush (x:=rowData486) (by decide +kernel) g486 (directPush (x:=rowData487) (by decide +kernel) g487 (directPush (x:=rowData488) (by decide +kernel) g488 (directPush (x:=rowData489) (by decide +kernel) g489 (directPush (x:=rowData490) (by decide +kernel) g490 (directPush (x:=rowData491) (by decide +kernel) g491 (directPush (x:=rowData492) (by decide +kernel) g492 (directPush (x:=rowData493) (by decide +kernel) g493 (directPush (x:=rowData494) (by decide +kernel) g494 (directPush (x:=rowData495) (by decide +kernel) g495 (directPush (x:=rowData496) (by decide +kernel) g496 (directPush (x:=rowData497) (by decide +kernel) g497 (directPush (x:=rowData498) (by decide +kernel) g498 (directPush (x:=rowData499) (by decide +kernel) g499 (directPush (x:=rowData500) (by decide +kernel) g500 (directPush (x:=rowData501) (by decide +kernel) g501 (directPush (x:=rowData502) (by decide +kernel) g502 (directPush (x:=rowData503) (by decide +kernel) g503 (directPush (x:=rowData504) (by decide +kernel) g504 (directPush (x:=rowData505) (by decide +kernel) g505 (directPush (x:=rowData506) (by decide +kernel) g506 (directPush (x:=rowData507) (by decide +kernel) g507 (directPush (x:=rowData508) (by decide +kernel) g508 (directPush (x:=rowData509) (by decide +kernel) g509 (directPush (x:=rowData510) (by decide +kernel) g510 (directPush (x:=rowData511) (by decide +kernel) g511 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g512 : Good s u512 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 50 (by decide) u512 g169 (by decide +kernel) (by decide +kernel)
theorem g513 : Good s u513 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T1 55 (by decide) u513 g172 (by decide +kernel) (by decide +kernel)
theorem g514 : Good s u514 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 0 (by decide) u514 g175 (by decide +kernel) (by decide +kernel)
theorem g515 : Good s u515 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 5 (by decide) u515 g213 (by decide +kernel) (by decide +kernel)
theorem g516 : Good s u516 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 10 (by decide) u516 g226 (by decide +kernel) (by decide +kernel)
theorem g517 : Good s u517 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 15 (by decide) u517 g428 (by decide +kernel) (by decide +kernel)
theorem g518 : Good s u518 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 50 (by decide) u518 g432 (by decide +kernel) (by decide +kernel)
theorem g519 : Good s u519 :=
  Short.verify (d:=stride) hs stream_ok u519 [(0x199b804001c1c07000000000000000000000000000000000000000000000000000000000000000,bundle1), (0x3600000004c83f034c02e205c41e00000000005800000000b8260081a005412000e006000,bundle2), (0x4800b078008800000000603600340003400000000000000000,bundle3), (0x9000040000000120000000000000000000000000000000000000000,bundle4), (0x11460c1b9c45869c8b51d68850000d0001e06c0006c1381bb2580000000000000000000000000000,bundle5), (0x3c71711e38b89a2aa40300c0c000000000010007003200640000000680120001d0000000018c0263,bundle6), (0x1b4164eb735b4b04f6ad9ebb7c23d148f9c159f3a6cd4f721b57b6f12e362e2a80ce1e7e93961bb0,bundle7)] (Packet.add 3 g512 (Packet.add 24 g513 (Packet.add 29 g514 (Packet.add 13 g515 (Packet.add 24 g516 (Packet.add 11 g517 (Packet.add 18 g518 (partial_zero s)))))))) (by decide +kernel)
theorem g520 : Good s u520 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 20 (by decide) u520 g206 (by decide +kernel) (by decide +kernel)
theorem g521 : Good s u521 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T0 55 (by decide) u521 g430 (by decide +kernel) (by decide +kernel)
theorem g522 : Good s u522 :=
  Short.verify (d:=stride) hs stream_ok u522 [(0x399880e00240501405000000000000000000000000000000000000000000000000000000000000,bundle1), (0x32000000a65ef3e8c9ee0b7c16fd0000000000f000000000c02e0a81600340c0010002400,bundle2), (0x4001905c00c000005400681800300006400000000000000000,bundle3), (0xc800028000000060000000000000000000000000000000000000000,bundle4), (0x5e897e8c72b828f71872b82ac0000a000040400004002038f3080000000000000000000000000000,bundle5), (0x3aa2fa9d517d43ddc01d0600300000000001001d0024003c0000000e800a00009000000001e6221d,bundle6), (0xe0c02975e008b928e576937812e70d83b2bd78c3898e0243412d3dacaea43b365a960ef56399336d,bundle7)] (Packet.add 28 g512 (Packet.add 7 g513 (Packet.add 2 g514 (Packet.add 14 g520 (Packet.add 28 g515 (Packet.add 3 g516 (Packet.add 21 g517 (Packet.add 17 g521 (Packet.add 24 g519 (partial_zero s)))))))))) (by decide +kernel)
theorem g523 : Good s u523 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 25 (by decide) u523 g185 (by decide +kernel) (by decide +kernel)
theorem g524 : Good s u524 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 0 (by decide) u524 g419 (by decide +kernel) (by decide +kernel)
theorem g525 : Good s u525 :=
  Short.verify (d:=stride) hs stream_ok u525 [(0x19c801a00781b06c16000000000000000000000000000000000000000000000000000000000000,bundle1), (0x3a0000008bdd1239ae9572aae54600000000004000000000080c0b8360054030018001400,bundle2), (0xe001a07800b000002400102c006c0004400000000000000000,bundle3), (0xc8000e00000000d0000000000000000000000000000000000000000,bundle4), (0x3c047dbe719e685a338475751000150001b03c0003c17e81e6980000000000000000000000000000,bundle5), (0xdb5231eda918f12b3c0f01f69000000000040015002e002800000005801c000170000000016a4175,bundle6), (0x56011314fe89d4792fc5d062a96ee23294b7c093db41dc83302144c022334f882995accf7be5ab18,bundle7)] (Packet.add 10 g512 (Packet.add 18 g513 (Packet.add 14 g514 (Packet.add 26 g523 (Packet.add 6 g520 (Packet.add 14 g515 (Packet.add 7 g516 (Packet.add 5 g524 (Packet.add 13 g517 (Packet.add 9 g519 (Packet.add 7 g522 (partial_zero s)))))))))))) (by decide +kernel)
theorem g526 : Good s u526 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 30 (by decide) u526 g156 (by decide +kernel) (by decide +kernel)
theorem g527 : Good s u527 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 5 (by decide) u527 g156 (by decide +kernel) (by decide +kernel)
theorem g528 : Good s u528 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 40 (by decide) u528 g156 (by decide +kernel) (by decide +kernel)
theorem g529 : Good s u529 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 5 (by decide) u529 g336 (by decide +kernel) (by decide +kernel)
theorem g530 : Good s u530 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 10 (by decide) u530 g338 (by decide +kernel) (by decide +kernel)
theorem g531 : Good s u531 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 15 (by decide) u531 g339 (by decide +kernel) (by decide +kernel)
theorem g532 : Good s u532 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 20 (by decide) u532 g340 (by decide +kernel) (by decide +kernel)
theorem g533 : Good s u533 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 25 (by decide) u533 g341 (by decide +kernel) (by decide +kernel)
theorem g534 : Good s u534 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 35 (by decide) u534 g160 (by decide +kernel) (by decide +kernel)
theorem g535 : Good s u535 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 10 (by decide) u535 g160 (by decide +kernel) (by decide +kernel)
theorem g536 : Good s u536 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 45 (by decide) u536 g160 (by decide +kernel) (by decide +kernel)
theorem g537 : Good s u537 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 30 (by decide) u537 g343 (by decide +kernel) (by decide +kernel)
theorem g538 : Good s u538 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 35 (by decide) u538 g162 (by decide +kernel) (by decide +kernel)
theorem g539 : Good s u539 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 40 (by decide) u539 g344 (by decide +kernel) (by decide +kernel)
theorem g540 : Good s u540 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 45 (by decide) u540 g345 (by decide +kernel) (by decide +kernel)
theorem g541 : Good s u541 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 50 (by decide) u541 g163 (by decide +kernel) (by decide +kernel)
theorem g542 : Good s u542 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T1 55 (by decide) u542 g346 (by decide +kernel) (by decide +kernel)
theorem g543 : Good s u543 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 0 (by decide) u543 g347 (by decide +kernel) (by decide +kernel)
theorem g544 : Good s u544 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 5 (by decide) u544 g348 (by decide +kernel) (by decide +kernel)
theorem g545 : Good s u545 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 10 (by decide) u545 g166 (by decide +kernel) (by decide +kernel)
theorem g546 : Good s u546 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 15 (by decide) u546 g167 (by decide +kernel) (by decide +kernel)
theorem g547 : Good s u547 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 20 (by decide) u547 g356 (by decide +kernel) (by decide +kernel)
theorem g548 : Good s u548 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 25 (by decide) u548 g360 (by decide +kernel) (by decide +kernel)
theorem g549 : Good s u549 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 30 (by decide) u549 g364 (by decide +kernel) (by decide +kernel)
theorem g550 : Good s u550 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 35 (by decide) u550 g381 (by decide +kernel) (by decide +kernel)
theorem g551 : Good s u551 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 40 (by decide) u551 g382 (by decide +kernel) (by decide +kernel)
theorem g552 : Good s u552 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 45 (by decide) u552 g384 (by decide +kernel) (by decide +kernel)
theorem g553 : Good s u553 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 50 (by decide) u553 g385 (by decide +kernel) (by decide +kernel)
theorem g554 : Good s u554 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T2 55 (by decide) u554 g387 (by decide +kernel) (by decide +kernel)
theorem g555 : Good s u555 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 0 (by decide) u555 g388 (by decide +kernel) (by decide +kernel)
theorem g556 : Good s u556 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 5 (by decide) u556 g231 (by decide +kernel) (by decide +kernel)
theorem g557 : Good s u557 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 30 (by decide) u557 g434 (by decide +kernel) (by decide +kernel)
theorem g558 : Good s u558 :=
  Short.verify (d:=stride) hs stream_ok u558 [(0xa00000000000000900000000000000002e0000000000000000000000000000000,bundle0), (0x982b0e01a004c1404c0b003000000000000a84c00007100000000000000000000000000000000000,bundle1), (0x1e82c5200f231f443ce8292c2f6e29f18e08dc000c00000068020382c006c00e034001002,bundle2), (0x3800b034002e00003c00800a00040002400000000000000000,bundle3), (0xe000090000000180000000000000000000000000000000000000000,bundle4), (0x9012fa9b4f06183f72d81a9af7f2275f5b6b6c507b2b5843700f9ebcd5f60031e531680000000000,bundle5), (0xa2b65e0766e06f168816b75d300000000008000f0006003c0f044008800c0281ef00190000771e58,bundle6), (0xa5810dae252db89251c36702f11aab8a57e3ad929c97b7d081dbc56cfa1b80359c458f3ceef68903,bundle7)] (Packet.join (Packet.join (Packet.add 30 g526 (Packet.add 13 g527 (Packet.add 1 g528 (Packet.add 21 g529 (Packet.add 11 g530 (Packet.add 4 g531 (Packet.add 5 g532 (Packet.add 23 g533 (Packet.add 15 g534 (Packet.add 28 g535 (Packet.add 1 g536 (Packet.add 28 g537 (partial_zero s))))))))))))) (Packet.add 21 g538 (Packet.add 9 g539 (Packet.add 18 g540 (Packet.add 17 g541 (Packet.add 16 g542 (Packet.add 30 g543 (Packet.add 14 g544 (Packet.add 16 g545 (Packet.add 2 g546 (Packet.add 10 g512 (Packet.add 19 g513 (Packet.add 16 g547 (partial_zero s)))))))))))))) (Packet.join (Packet.add 6 g514 (Packet.add 30 g548 (Packet.add 6 g549 (Packet.add 4 g550 (Packet.add 25 g551 (Packet.add 19 g552 (Packet.add 7 g553 (Packet.add 12 g554 (Packet.add 25 g555 (Packet.add 26 g520 (Packet.add 12 g515 (Packet.add 10 g556 (partial_zero s))))))))))))) (Packet.add 2 g524 (Packet.add 15 g517 (Packet.add 29 g557 (Packet.add 16 g519 (Packet.add 21 g522 (Packet.add 14 g525 (partial_zero s))))))))) (by decide +kernel)
theorem g559 : Good s u559 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 10 (by decide) u559 g337 (by decide +kernel) (by decide +kernel)
theorem g560 : Good s u560 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 15 (by decide) u560 g386 (by decide +kernel) (by decide +kernel)
theorem g561 : Good s u561 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 35 (by decide) u561 g432 (by decide +kernel) (by decide +kernel)
theorem g562 : Good s u562 :=
  Short.verify (d:=stride) hs stream_ok u562 [(0x680000000000000c8000000000000000000000000000000000000000000000000,bundle0), (0x534fcc818002000072e700380000000000083000001d100000000000000000000000000000000000,bundle1), (0xe93932071cfc851c908796212c698f49d1c157360000000a81c0f012007018b830006814,bundle2), (0x80170400053c00048008834002c0003800000000000000000,bundle3), (0xe0000b0000000030000000000000000000000000000000000000000,bundle4), (0x1a614238f22e4cf7bf62e1854c0e598dc8409742e9e878a4cf6a3b1c39670039732ed10000000000,bundle5), (0x150c138f899e830c1c0144ec900000000008001e001000001d00c0098012069b878013000071c10e,bundle6), (0xa0000659d74a3b9f663915585f6e110a3aef6c0ea92b446d12764305274090796cbfd03bebc3b4de,bundle7)] (Packet.join (Packet.join (Packet.add 23 g526 (Packet.add 14 g527 (Packet.add 29 g528 (Packet.add 14 g529 (Packet.add 21 g559 (Packet.add 6 g530 (Packet.add 13 g531 (Packet.add 26 g532 (Packet.add 18 g533 (Packet.add 27 g534 (Packet.add 21 g535 (Packet.add 14 g536 (partial_zero s))))))))))))) (Packet.add 18 g537 (Packet.add 19 g538 (Packet.add 7 g539 (Packet.add 2 g540 (Packet.add 13 g541 (Packet.add 15 g542 (Packet.add 1 g543 (Packet.add 15 g544 (Packet.add 2 g545 (Packet.add 26 g546 (Packet.add 16 g512 (Packet.add 25 g513 (partial_zero s)))))))))))))) (Packet.join (Packet.add 30 g547 (Packet.add 22 g514 (Packet.add 30 g548 (Packet.add 25 g549 (Packet.add 3 g550 (Packet.add 19 g551 (Packet.add 23 g552 (Packet.add 3 g553 (Packet.add 29 g560 (Packet.add 19 g554 (Packet.add 5 g555 (Packet.add 24 g523 (partial_zero s))))))))))))) (Packet.add 10 g520 (Packet.add 7 g515 (Packet.add 12 g516 (Packet.add 29 g556 (Packet.add 9 g517 (Packet.add 2 g561 (Packet.add 27 g522 (Packet.add 20 g525 (Packet.add 21 g558 (partial_zero s)))))))))))) (by decide +kernel)
theorem g563 : Good s u563 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 20 (by decide) u563 g301 (by decide +kernel) (by decide +kernel)
theorem g564 : Good s u564 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 40 (by decide) u564 g187 (by decide +kernel) (by decide +kernel)
theorem g565 : Good s u565 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 25 (by decide) u565 g302 (by decide +kernel) (by decide +kernel)
theorem g566 : Good s u566 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 30 (by decide) u566 g304 (by decide +kernel) (by decide +kernel)
theorem g567 : Good s u567 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 45 (by decide) u567 g188 (by decide +kernel) (by decide +kernel)
theorem g568 : Good s u568 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 35 (by decide) u568 g306 (by decide +kernel) (by decide +kernel)
theorem g569 : Good s u569 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 50 (by decide) u569 g189 (by decide +kernel) (by decide +kernel)
theorem g570 : Good s u570 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 15 (by decide) u570 g189 (by decide +kernel) (by decide +kernel)
theorem g571 : Good s u571 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 40 (by decide) u571 g307 (by decide +kernel) (by decide +kernel)
theorem g572 : Good s u572 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 45 (by decide) u572 g309 (by decide +kernel) (by decide +kernel)
theorem g573 : Good s u573 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T2 55 (by decide) u573 g190 (by decide +kernel) (by decide +kernel)
theorem g574 : Good s u574 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 50 (by decide) u574 g250 (by decide +kernel) (by decide +kernel)
theorem g575 : Good s u575 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 0 (by decide) u575 g250 (by decide +kernel) (by decide +kernel)
noncomputable def grid8 : List ℕ := [rowData512, rowData513, rowData514, rowData515, rowData516, rowData517, rowData518, rowData519, rowData520, rowData521, rowData522, rowData523, rowData524, rowData525, rowData526, rowData527, rowData528, rowData529, rowData530, rowData531, rowData532, rowData533, rowData534, rowData535, rowData536, rowData537, rowData538, rowData539, rowData540, rowData541, rowData542, rowData543, rowData544, rowData545, rowData546, rowData547, rowData548, rowData549, rowData550, rowData551, rowData552, rowData553, rowData554, rowData555, rowData556, rowData557, rowData558, rowData559, rowData560, rowData561, rowData562, rowData563, rowData564, rowData565, rowData566, rowData567, rowData568, rowData569, rowData570, rowData571, rowData572, rowData573, rowData574, rowData575]
noncomputable def bundle8 : Short.Bucket s stream stride :=
  ⟨grid8,by decide +kernel,directPush (x:=rowData512) (by decide +kernel) g512 (directPush (x:=rowData513) (by decide +kernel) g513 (directPush (x:=rowData514) (by decide +kernel) g514 (directPush (x:=rowData515) (by decide +kernel) g515 (directPush (x:=rowData516) (by decide +kernel) g516 (directPush (x:=rowData517) (by decide +kernel) g517 (directPush (x:=rowData518) (by decide +kernel) g518 (directPush (x:=rowData519) (by decide +kernel) g519 (directPush (x:=rowData520) (by decide +kernel) g520 (directPush (x:=rowData521) (by decide +kernel) g521 (directPush (x:=rowData522) (by decide +kernel) g522 (directPush (x:=rowData523) (by decide +kernel) g523 (directPush (x:=rowData524) (by decide +kernel) g524 (directPush (x:=rowData525) (by decide +kernel) g525 (directPush (x:=rowData526) (by decide +kernel) g526 (directPush (x:=rowData527) (by decide +kernel) g527 (directPush (x:=rowData528) (by decide +kernel) g528 (directPush (x:=rowData529) (by decide +kernel) g529 (directPush (x:=rowData530) (by decide +kernel) g530 (directPush (x:=rowData531) (by decide +kernel) g531 (directPush (x:=rowData532) (by decide +kernel) g532 (directPush (x:=rowData533) (by decide +kernel) g533 (directPush (x:=rowData534) (by decide +kernel) g534 (directPush (x:=rowData535) (by decide +kernel) g535 (directPush (x:=rowData536) (by decide +kernel) g536 (directPush (x:=rowData537) (by decide +kernel) g537 (directPush (x:=rowData538) (by decide +kernel) g538 (directPush (x:=rowData539) (by decide +kernel) g539 (directPush (x:=rowData540) (by decide +kernel) g540 (directPush (x:=rowData541) (by decide +kernel) g541 (directPush (x:=rowData542) (by decide +kernel) g542 (directPush (x:=rowData543) (by decide +kernel) g543 (directPush (x:=rowData544) (by decide +kernel) g544 (directPush (x:=rowData545) (by decide +kernel) g545 (directPush (x:=rowData546) (by decide +kernel) g546 (directPush (x:=rowData547) (by decide +kernel) g547 (directPush (x:=rowData548) (by decide +kernel) g548 (directPush (x:=rowData549) (by decide +kernel) g549 (directPush (x:=rowData550) (by decide +kernel) g550 (directPush (x:=rowData551) (by decide +kernel) g551 (directPush (x:=rowData552) (by decide +kernel) g552 (directPush (x:=rowData553) (by decide +kernel) g553 (directPush (x:=rowData554) (by decide +kernel) g554 (directPush (x:=rowData555) (by decide +kernel) g555 (directPush (x:=rowData556) (by decide +kernel) g556 (directPush (x:=rowData557) (by decide +kernel) g557 (directPush (x:=rowData558) (by decide +kernel) g558 (directPush (x:=rowData559) (by decide +kernel) g559 (directPush (x:=rowData560) (by decide +kernel) g560 (directPush (x:=rowData561) (by decide +kernel) g561 (directPush (x:=rowData562) (by decide +kernel) g562 (directPush (x:=rowData563) (by decide +kernel) g563 (directPush (x:=rowData564) (by decide +kernel) g564 (directPush (x:=rowData565) (by decide +kernel) g565 (directPush (x:=rowData566) (by decide +kernel) g566 (directPush (x:=rowData567) (by decide +kernel) g567 (directPush (x:=rowData568) (by decide +kernel) g568 (directPush (x:=rowData569) (by decide +kernel) g569 (directPush (x:=rowData570) (by decide +kernel) g570 (directPush (x:=rowData571) (by decide +kernel) g571 (directPush (x:=rowData572) (by decide +kernel) g572 (directPush (x:=rowData573) (by decide +kernel) g573 (directPush (x:=rowData574) (by decide +kernel) g574 (directPush (x:=rowData575) (by decide +kernel) g575 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
theorem g576 : Good s u576 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 20 (by decide) u576 g250 (by decide +kernel) (by decide +kernel)
theorem g577 : Good s u577 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T3 55 (by decide) u577 g311 (by decide +kernel) (by decide +kernel)
theorem g578 : Good s u578 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 5 (by decide) u578 g311 (by decide +kernel) (by decide +kernel)
theorem g579 : Good s u579 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 0 (by decide) u579 g252 (by decide +kernel) (by decide +kernel)
theorem g580 : Good s u580 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 40 (by decide) u580 g313 (by decide +kernel) (by decide +kernel)
theorem g581 : Good s u581 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 5 (by decide) u581 g313 (by decide +kernel) (by decide +kernel)
theorem g582 : Good s u582 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 45 (by decide) u582 g314 (by decide +kernel) (by decide +kernel)
theorem g583 : Good s u583 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 10 (by decide) u583 g314 (by decide +kernel) (by decide +kernel)
theorem g584 : Good s u584 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 50 (by decide) u584 g315 (by decide +kernel) (by decide +kernel)
theorem g585 : Good s u585 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 15 (by decide) u585 g315 (by decide +kernel) (by decide +kernel)
theorem g586 : Good s u586 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 10 (by decide) u586 g82 (by decide +kernel) (by decide +kernel)
theorem g587 : Good s u587 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T0 55 (by decide) u587 g586 (by decide +kernel) (by decide +kernel)
theorem g588 : Good s u588 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 20 (by decide) u588 g586 (by decide +kernel) (by decide +kernel)
theorem g589 : Good s u589 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T1 0 (by decide) u589 g318 (by decide +kernel) (by decide +kernel)
theorem g590 : Good s u590 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 25 (by decide) u590 g318 (by decide +kernel) (by decide +kernel)
theorem g591 : Good s u591 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T1 5 (by decide) u591 g319 (by decide +kernel) (by decide +kernel)
theorem g592 : Good s u592 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 30 (by decide) u592 g319 (by decide +kernel) (by decide +kernel)
theorem g593 : Good s u593 :=
  AffineBundle.recover ready fiveMask_ok routeM2D6T0 40 (by decide) u593 g82 (by decide +kernel) (by decide +kernel)
theorem g594 : Good s u594 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 15 (by decide) u594 g194 (by decide +kernel) (by decide +kernel)
theorem g595 : Good s u595 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 20 (by decide) u595 g195 (by decide +kernel) (by decide +kernel)
theorem g596 : Good s u596 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 25 (by decide) u596 g195 (by decide +kernel) (by decide +kernel)
theorem g597 : Good s u597 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 25 (by decide) u597 g196 (by decide +kernel) (by decide +kernel)
theorem g598 : Good s u598 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 30 (by decide) u598 g196 (by decide +kernel) (by decide +kernel)
theorem g599 : Good s u599 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 50 (by decide) u599 g196 (by decide +kernel) (by decide +kernel)
theorem g600 : Good s u600 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 30 (by decide) u600 g199 (by decide +kernel) (by decide +kernel)
theorem g601 : Good s u601 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 35 (by decide) u601 g324 (by decide +kernel) (by decide +kernel)
theorem g602 : Good s u602 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 35 (by decide) u602 g200 (by decide +kernel) (by decide +kernel)
theorem g603 : Good s u603 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 35 (by decide) u603 g200 (by decide +kernel) (by decide +kernel)
theorem g604 : Good s u604 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 40 (by decide) u604 g326 (by decide +kernel) (by decide +kernel)
theorem g605 : Good s u605 :=
  AffineBundle.recover ready fiveMask_ok routeM2D3T3 40 (by decide) u605 g201 (by decide +kernel) (by decide +kernel)
theorem g606 : Good s u606 :=
  AffineBundle.recover ready fiveMask_ok routeM2D4T2 40 (by decide) u606 g201 (by decide +kernel) (by decide +kernel)
theorem g607 : Good s u607 :=
  AffineBundle.recover ready fiveMask_ok routeM2D5T1 55 (by decide) u607 g201 (by decide +kernel) (by decide +kernel)
theorem g608 : Good s u608 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T1 10 (by decide) u608 g327 (by decide +kernel) (by decide +kernel)
theorem g609 : Good s u609 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 45 (by decide) u609 g327 (by decide +kernel) (by decide +kernel)
theorem g610 : Good s u610 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 50 (by decide) u610 g328 (by decide +kernel) (by decide +kernel)
theorem g611 : Good s u611 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T4 55 (by decide) u611 g330 (by decide +kernel) (by decide +kernel)
theorem g612 : Good s u612 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T5 0 (by decide) u612 g331 (by decide +kernel) (by decide +kernel)
theorem g613 : Good s u613 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T5 5 (by decide) u613 g332 (by decide +kernel) (by decide +kernel)
theorem g614 : Good s u614 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T5 10 (by decide) u614 g333 (by decide +kernel) (by decide +kernel)
theorem g615 : Good s u615 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T5 15 (by decide) u615 g354 (by decide +kernel) (by decide +kernel)
theorem g616 : Good s u616 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T1 15 (by decide) u616 g387 (by decide +kernel) (by decide +kernel)
theorem g617 : Good s u617 :=
  AffineBundle.recover ready fiveMask_ok routeM2D1T1 20 (by decide) u617 g388 (by decide +kernel) (by decide +kernel)
theorem g618 : Good s u618 :=
  AffineBundle.recover ready fiveMask_ok routeM2D2T5 20 (by decide) u618 g228 (by decide +kernel) (by decide +kernel)
theorem g619 : Good s u619 :=
  AffineBundle.recover ready fiveMask_ok routeM2D0T0 55 (by decide) u619 g434 (by decide +kernel) (by decide +kernel)
theorem g620 : Good s u620 :=
  Short.verify (d:=stride) hs stream_ok u620 [(0x300207360000000cc8000000000000002bb000c00000000000000000000000000,bundle0), (0x89c4d880a05901d04d10001cd00300000009e7a00019e00010300000472604c00000000000000000,bundle1), (0x9d0c2840523f74029a7eebf74519fb43deb64674397a52a420005e0603607832006002380acd481d,bundle2), (0x1302400000000000000000000006801a0640025c0d0540090380068000601b5eb148bc00d0a42,bundle3), (0x836206577bba673c5bbd1070200000800000001a0000000000000000000000000000000000000000,bundle4), (0xf2d9a274f696a9abce71bf982ea8ce1652320785dac3151a90713852d20a0356c2d386cce1c1f16c,bundle5), (0xa00ca6499d48198b9806aeeef00000000000800206b400281a05800c80170280e78018000127ca78,bundle6), (0x8800f54b272559223e9d5134b919dbda5c28256e3871a370d6d90bbe78067d802051e0474a82bef0,bundle7), (0xe10e6d6085d06fcde1c035c0f89e4b79ecb11e031a8fee65a1d4610b81c445600f0c03003b4ef68e,bundle8)] (Packet.join (Packet.join (Packet.add 9 g576 (Packet.add 19 g577 (Packet.add 4 g578 (Packet.add 3 g579 (Packet.add 24 g580 (Packet.add 13 g581 (Packet.add 29 g582 (Packet.add 11 g583 (Packet.add 7 g584 (Packet.add 9 g585 (Packet.add 6 g586 (Packet.add 21 g587 (partial_zero s))))))))))))) (Packet.add 2 g588 (Packet.add 1 g589 (Packet.add 9 g590 (Packet.add 1 g591 (Packet.add 2 g592 (Packet.add 18 g593 (Packet.add 3 g594 (Packet.add 23 g595 (Packet.add 25 g596 (Packet.add 23 g597 (Packet.add 5 g598 (Packet.add 9 g599 (partial_zero s)))))))))))))) (Packet.join (Packet.add 10 g600 (Packet.add 7 g601 (Packet.add 2 g602 (Packet.add 2 g603 (Packet.add 6 g604 (Packet.add 7 g605 (Packet.add 6 g606 (Packet.add 19 g607 (Packet.add 11 g608 (Packet.add 6 g609 (Packet.add 23 g610 (Packet.add 15 g611 (partial_zero s))))))))))))) (Packet.add 28 g612 (Packet.add 4 g613 (Packet.add 6 g614 (Packet.add 19 g615 (Packet.add 28 g616 (Packet.add 20 g617 (Packet.add 8 g618 (Packet.add 17 g619 (partial_zero s))))))))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System193
