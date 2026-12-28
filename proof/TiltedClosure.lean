module
public import HorizontalCylinder

@[expose] public section
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology
noncomputable section
namespace Tilt32
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p8 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quad v) + ((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))))
def p16 (v : Params) : Pol := ((p8 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((p8 v) + (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 6) * (p6 v))))
def p32 (v : Params) : Pol := ((p16 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v))) + (C (v 6 0 8) * (p8 v)))) * ((p16 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v))) + (C (v 6 1 8) * (p8 v))))
def p24 (v : Params) : Pol := ((p16 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 8) * (p8 v)))) * ((p16 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 8) * (p8 v)))) - (p32 v)
def p56 (v : Params) : Pol := ((p32 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))) * ((p24 v) + (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 16) * (p16 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt32

namespace Tilt45
def p8 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quart v) + (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v))))
def p12 (v : Params) : Pol := ((p8 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p24 (v : Params) : Pol := ((p12 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))) * ((p12 v) + (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v))))
def p14 (v : Params) : Pol := ((p12 v) + (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))) * ((p12 v) + (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (((((v 5 0 4) + (v 5 1 4) - (v 6 0 4))) + ((v 5 0 8)*(v 5 1 8) - (v 6 0 8)*(((v 5 0 8) + (v 5 1 8) - (v 6 0 8)))))) * (quart v))) + (C (((v 5 0 8) + (v 5 1 8) - (v 6 0 8))) * (p8 v)))) - (p24 v)
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v))))
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 24) * (p24 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 24) * (p24 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt45

namespace Tilt47
def p8 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quart v) + (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v))))
def p12 (v : Params) : Pol := ((p8 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p14 (v : Params) : Pol := ((p12 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))) * ((quad v) + ((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v))))
def p26 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 26) * (p26 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 26) * (p26 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 26) * (p26 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 26) * (p26 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 26) * (p26 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt47

namespace Tilt48
def p8 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quart v) + (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v))))
def p10 (v : Params) : Pol := ((p8 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quad v) + ((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))))
def p14 (v : Params) : Pol := ((p10 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))) * ((quart v) + (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 10) * (p10 v))))
def p24 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 10) * (p10 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 10) * (p10 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 24) * (p24 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 10) * (p10 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 24) * (p24 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt48

namespace Tilt49
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p8 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quad v) + ((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))))
def p14 (v : Params) : Pol := ((p8 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((p6 v) + ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v))) + (C (v 6 0 8) * (p8 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v))) + (C (v 6 1 8) * (p8 v))))
def p22 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 8) * (p8 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 8) * (p8 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 22) * (p22 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 22) * (p22 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 22) * (p22 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 22) * (p22 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 22) * (p22 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt49

namespace Tilt52
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p10 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p20 (v : Params) : Pol := ((p10 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((p10 v) + (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 6) * (p6 v))))
def p16 (v : Params) : Pol := ((p10 v) + (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v)))) * ((p10 v) + (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v)))) - (p20 v)
def p40 (v : Params) : Pol := ((p20 v) + (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 10) * (p10 v))) + (C (v 7 0 16) * (p16 v)))) * ((p20 v) + (((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 10) * (p10 v))) + (C (v 7 1 16) * (p16 v))))
def p56 (v : Params) : Pol := ((p40 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 10) * (p10 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v)))) * ((p16 v) + ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 10) * (p10 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt52

namespace Tilt53
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p10 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p20 (v : Params) : Pol := ((p10 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((p10 v) + (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 6) * (p6 v))))
def p16 (v : Params) : Pol := ((p10 v) + (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v)))) * ((p10 v) + (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v)))) - (p20 v)
def p36 (v : Params) : Pol := ((p20 v) + (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 10) * (p10 v))) + (C (v 7 0 16) * (p16 v)))) * ((p16 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 10) * (p10 v))))
def p56 (v : Params) : Pol := ((p36 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 10) * (p10 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v)))) * ((p20 v) + (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 10) * (p10 v))) + (C (v 8 1 16) * (p16 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt53

namespace Tilt54
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p10 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p14 (v : Params) : Pol := ((p10 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((quart v) + (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v))) + (C (v 6 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v))) + (C (v 6 1 10) * (p10 v))))
def p24 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 10) * (p10 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 10) * (p10 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 24) * (p24 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 10) * (p10 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 24) * (p24 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt54

namespace Tilt55
def p6 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((quad v) + ((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))))
def p7 (v : Params) : Pol := ((p6 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((X:Pol) + (C (v 4 1 0) * (1:Pol)))
def p14 (v : Params) : Pol := ((p7 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 6) * (p6 v)))) * ((p7 v) + (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 6) * (p6 v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 6) * (p6 v))) + (C (v 6 0 7) * (p7 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 6) * (p6 v))) + (C (v 6 1 7) * (p7 v))))
def p21 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 6) * (p6 v))) + (C (v 7 0 7) * (p7 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 6) * (p6 v))) + (C (v 7 1 7) * (p7 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 6) * (p6 v))) + (C (v 8 0 7) * (p7 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 21) * (p21 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 6) * (p6 v))) + (C (v 8 1 7) * (p7 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 21) * (p21 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 7) * (p7 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 21) * (p21 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 7) * (p7 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 21) * (p21 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 6) * (p6 v))) + (C (v 9 0 7) * (p7 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 21) * (p21 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt55

namespace Tilt56
def p5 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((X:Pol) + (C (v 3 1 0) * (1:Pol)))
def p10 (v : Params) : Pol := ((p5 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((p5 v) + ((((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))) + (C (v 4 1 4) * (quart v))))
def p14 (v : Params) : Pol := ((p10 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 5) * (p5 v)))) * ((quart v) + (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 5) * (p5 v))) + (C (v 6 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 5) * (p5 v))) + (C (v 6 1 10) * (p10 v))))
def p24 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 5) * (p5 v))) + (C (v 7 0 10) * (p10 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 5) * (p5 v))) + (C (v 7 1 10) * (p10 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 5) * (p5 v))) + (C (v 8 0 10) * (p10 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 24) * (p24 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 5) * (p5 v))) + (C (v 8 1 10) * (p10 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 24) * (p24 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 10) * (p10 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt56

namespace Tilt57
def p5 (v : Params) : Pol := ((quart v) + (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))) * ((X:Pol) + (C (v 3 1 0) * (1:Pol)))
def p9 (v : Params) : Pol := ((p5 v) + ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))) * ((quart v) + (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))))
def p14 (v : Params) : Pol := ((p9 v) + (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 5) * (p5 v)))) * ((p5 v) + ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))))
def p28 (v : Params) : Pol := ((p14 v) + ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 5) * (p5 v))) + (C (v 6 0 9) * (p9 v)))) * ((p14 v) + ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 5) * (p5 v))) + (C (v 6 1 9) * (p9 v))))
def p23 (v : Params) : Pol := ((p14 v) + ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 5) * (p5 v))) + (C (v 7 0 9) * (p9 v)))) * ((p14 v) + ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 5) * (p5 v))) + (C (v 7 1 9) * (p9 v)))) - (p28 v)
def p56 (v : Params) : Pol := ((p28 v) + ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 5) * (p5 v))) + (C (v 8 0 9) * (p9 v))) + (C (v 8 0 14) * (p14 v))) + (C (v 8 0 23) * (p23 v)))) * ((p28 v) + ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 5) * (p5 v))) + (C (v 8 1 9) * (p9 v))) + (C (v 8 1 14) * (p14 v))) + (C (v 8 1 23) * (p23 v))))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 9) * (p9 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 23) * (p23 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem shift_output (v : Params) (s : ℝ) : output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 9) * (p9 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 23) * (p23 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 5) * (p5 v))) + (C (v 9 0 9) * (p9 v))) + (C (v 9 0 14) * (p14 v))) + (C (v 9 0 23) * (p23 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Tilt57
inductive TLabel where
 | t32
 | t45
 | t47
 | t48
 | t49
 | t52
 | t53
 | t54
 | t55
 | t56
 | t57
def tiltedOutput : TLabel → Params → Pol
 | .t32 => Tilt32.output
 | .t45 => Tilt45.output
 | .t47 => Tilt47.output
 | .t48 => Tilt48.output
 | .t49 => Tilt49.output
 | .t52 => Tilt52.output
 | .t53 => Tilt53.output
 | .t54 => Tilt54.output
 | .t55 => Tilt55.output
 | .t56 => Tilt56.output
 | .t57 => Tilt57.output
theorem tilt_shift (l : TLabel) (v : Params) (s : ℝ) :
    tiltedOutput l (shift v s) = tiltedOutput l v + C s * quart v := by
  cases l with
  | t32 => exact Tilt32.shift_output v s
  | t45 => exact Tilt45.shift_output v s
  | t47 => exact Tilt47.shift_output v s
  | t48 => exact Tilt48.shift_output v s
  | t49 => exact Tilt49.shift_output v s
  | t52 => exact Tilt52.shift_output v s
  | t53 => exact Tilt53.shift_output v s
  | t54 => exact Tilt54.shift_output v s
  | t55 => exact Tilt55.shift_output v s
  | t56 => exact Tilt56.shift_output v s
  | t57 => exact Tilt57.shift_output v s

def eB : Base := WithLp.toLp 2 fun i : Fin 51 => if i.val = 50 then 1 else 0
def rise (d : ℝ × ℝ) : Full := pair (d.2 • eB) d.1
def slopeDir (v : Params) : ℝ × ℝ := (1,(quart v).coeff 3)
def rawTilted : Set Full :=
    {z | ∃ (l : TLabel) (v : Params), normalized (tiltedOutput l v) ∧ project (tiltedOutput l v) = z}

theorem rise_cont : Continuous rise :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Base ℝ).symm.continuous.comp
    ((continuous_snd.smul continuous_const).prodMk continuous_fst)

theorem project_add_quart (p : Pol) (v : Params) (s : ℝ) :
    project (p+C s*quart v) = project p + rise (s • slopeDir v) := by
  have b : projectBase (p+C s*quart v) = projectBase p + (s*(quart v).coeff 3) • eB := by
    apply PiLp.ext
    intro i
    change (if i.val = 50 then (p+C s*quart v).coeff 3 else (p+C s*quart v).coeff (i.val+5)) =
      (if i.val = 50 then p.coeff 3 else p.coeff (i.val+5)) +
      (s*(quart v).coeff 3) * (if i.val = 50 then 1 else 0)
    split
    · simp [coeff_C_mul]
    · have hi : (quart v).coeff (i.val + 5) = 0 :=
        coeff_eq_zero_of_natDegree_lt ((quart_jet v).cap.trans_lt (by omega))
      simp [coeff_C_mul,hi]
  change pair _ _ = pair (projectBase p + (s*((quart v).coeff 3)) • eB) (p.coeff 4 + s*1)
  simp only [b, coeff_add, coeff_C_mul, quart_head, mul_one]

theorem tilted_actual_line {z : Full} (hz : z ∈ rawTilted) :
    ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ ∀ t : ℝ, z + rise (t • u) ∈ rawTilted := by
  obtain ⟨l,v,hn,rfl⟩ := hz
  have hnon : slopeDir v ≠ 0 := by
    intro he
    have := congrArg Prod.fst he
    change (1:ℝ) = 0 at this
    norm_num at this
  have hnorm := norm_ne_zero_iff.mpr hnon
  refine ⟨‖slopeDir v‖⁻¹ • slopeDir v, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]
  · intro t
    let k := t * ‖slopeDir v‖⁻¹
    refine ⟨l,shift v k, ?_, ?_⟩
    · obtain ⟨h1,h2⟩ := hn
      have high (j : Nat) (hj : 4<j) : (quart v).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt ((quart_jet v).cap.trans_lt hj)
      rw [tilt_shift]
      simp only [normalized,coeff_add,coeff_C_mul,high 56 (by decide), high 55 (by decide),mul_zero,add_zero,h1,h2,and_self]
    · rw [tilt_shift, project_add_quart, smul_smul]

theorem lines_survive_closure (T : Set Full) (line : ∀ z ∈ T,
    ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ ∀ t : ℝ, z + rise (t • u) ∈ T) (z : Full) (hz : z ∈ closure T) :
    ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ ∀ t : ℝ, z + rise (t • u) ∈ closure T := by
  obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose dir hunit hline using fun n => line _ (hw n)
  have hs (n : Nat) : dir n ∈ sphere 0 1 := by
    change dist (dir n) 0 = 1
    simpa only [dist_zero_right] using hunit n
  obtain ⟨u,hu,ψ,hψ,hdir⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).tendsto_subseq hs
  refine ⟨u,?_, ?_⟩
  · change dist u 0 = 1 at hu
    simpa only [dist_zero_right] using hu
  · intro t
    have hs' : Tendsto (fun n => t • dir (ψ n)) atTop (𝓝 (t • u)) := tendsto_const_nhds.smul hdir
    have hz' := hlim.comp hψ.tendsto_atTop
    have ht := hz'.add ((rise_cont.tendsto _).comp hs')
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => hline (ψ n) t)

theorem tilted_closed_lines (z : Full) (hz : z ∈ closure rawTilted) :
    ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ ∀ t : ℝ, z + rise (t • u) ∈ closure rawTilted :=
  lines_survive_closure _ (fun _ => tilted_actual_line) z hz

#print axioms tilt_shift
#print axioms project_add_quart
#print axioms tilted_actual_line
#print axioms tilted_closed_lines
end
end MF25.ChapterSix.HistoryJets
