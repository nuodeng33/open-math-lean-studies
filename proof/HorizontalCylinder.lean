module
public import HorizontalHistories
public import QuarticCompetition

@[expose] public section

/-! MF-25 chapter 6: normalized degree-56 horizontal histories. Exact changed readout,
fixed high coefficients, arbitrary quartic, and full-space-before-section closure. -/
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic
noncomputable section
def shift (v : Params) (s : ℝ) : Params := fun g i d =>
  if g = 9 ∧ i = 0 ∧ d = 4 then v g i d + s else v g i d
namespace Path17
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path17
namespace Path18
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path18
namespace Path22
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path22
namespace Path23
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path23
namespace Path24
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path24
namespace Path25
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path25
namespace Path28
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path28
namespace Path29
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path29
namespace Path30
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path30
namespace Path31
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path31
namespace Path35
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path35
namespace Path36
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path36
namespace Path37
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path37
namespace Path38
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path38
namespace Path39
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 44) * (p44 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 44) * (p44 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path39
namespace Path40
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path40
namespace Path41
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path41
namespace Path42
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path42
namespace Path43
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path43
namespace Path44
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path44
namespace Path46
theorem shift_output (v : Params) (s : ℝ) :
    output (shift v s) = output v + C s * quart v := by
  change ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4 + s) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) = ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v))) + C s * quart v
  simp only [map_add]
  ring
end Path46
inductive HLabel where
 | h17
 | h18
 | h22
 | h23
 | h24
 | h25
 | h28
 | h29
 | h30
 | h31
 | h35
 | h36
 | h37
 | h38
 | h39
 | h40
 | h41
 | h42
 | h43
 | h44
 | h46
def horizontalOutput : HLabel → Params → Pol
 | .h17 => Path17.output
 | .h18 => Path18.output
 | .h22 => Path22.output
 | .h23 => Path23.output
 | .h24 => Path24.output
 | .h25 => Path25.output
 | .h28 => Path28.output
 | .h29 => Path29.output
 | .h30 => Path30.output
 | .h31 => Path31.output
 | .h35 => Path35.output
 | .h36 => Path36.output
 | .h37 => Path37.output
 | .h38 => Path38.output
 | .h39 => Path39.output
 | .h40 => Path40.output
 | .h41 => Path41.output
 | .h42 => Path42.output
 | .h43 => Path43.output
 | .h44 => Path44.output
 | .h46 => Path46.output
theorem all_identity (l : HLabel) (v : Params) : (horizontalOutput l v).coeff 55 = 14 * (quart v).coeff 3 * (horizontalOutput l v).coeff 56 := by
  cases l with
  | h17 => exact Path17.identity v
  | h18 => exact Path18.identity v
  | h22 => exact Path22.identity v
  | h23 => exact Path23.identity v
  | h24 => exact Path24.identity v
  | h25 => exact Path25.identity v
  | h28 => exact Path28.identity v
  | h29 => exact Path29.identity v
  | h30 => exact Path30.identity v
  | h31 => exact Path31.identity v
  | h35 => exact Path35.identity v
  | h36 => exact Path36.identity v
  | h37 => exact Path37.identity v
  | h38 => exact Path38.identity v
  | h39 => exact Path39.identity v
  | h40 => exact Path40.identity v
  | h41 => exact Path41.identity v
  | h42 => exact Path42.identity v
  | h43 => exact Path43.identity v
  | h44 => exact Path44.identity v
  | h46 => exact Path46.identity v
theorem all_shift (l : HLabel) (v : Params) (s : ℝ) : horizontalOutput l (shift v s) = horizontalOutput l v + C s * quart v := by
  cases l with
  | h17 => exact Path17.shift_output v s
  | h18 => exact Path18.shift_output v s
  | h22 => exact Path22.shift_output v s
  | h23 => exact Path23.shift_output v s
  | h24 => exact Path24.shift_output v s
  | h25 => exact Path25.shift_output v s
  | h28 => exact Path28.shift_output v s
  | h29 => exact Path29.shift_output v s
  | h30 => exact Path30.shift_output v s
  | h31 => exact Path31.shift_output v s
  | h35 => exact Path35.shift_output v s
  | h36 => exact Path36.shift_output v s
  | h37 => exact Path37.shift_output v s
  | h38 => exact Path38.shift_output v s
  | h39 => exact Path39.shift_output v s
  | h40 => exact Path40.shift_output v s
  | h41 => exact Path41.shift_output v s
  | h42 => exact Path42.shift_output v s
  | h43 => exact Path43.shift_output v s
  | h44 => exact Path44.shift_output v s
  | h46 => exact Path46.shift_output v s

def projectBase (p : Pol) : Base := WithLp.toLp 2 fun i : Fin 51 =>
    if i.val = 50 then p.coeff 3 else p.coeff (i.val + 5)
def project (p : Pol) : Full := pair (projectBase p) (p.coeff 4)
def normalized (p : Pol) : Prop := p.coeff 56 = 1 ∧ p.coeff 55 = 0
def rawHorizontal : Set Full :=
    {z | ∃ (l : HLabel) (v : Params), normalized (horizontalOutput l v) ∧ project (horizontalOutput l v) = z}
def horizontalBases : Set Base := WithLp.fst '' rawHorizontal

theorem quart_head (v : Params) : (quart v).coeff 4 = 1 := by
  have cap (i : Nat) : (quad v + affine v i).natDegree ≤ 2 :=
    cap_add (quad_cap v) ((affine_cap v i).trans (by decide))
  have top (i : Nat) : (quad v + affine v i).coeff 2 = 1 := by
    rw [coeff_add, quad_head, coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (affine_cap _ _) (by decide : 1<2)), add_zero]
  change ((quad v + affine v 0) * (quad v + affine v 1)).coeff (2+2) = 1
  rw [coeff_mul_add_eq_of_natDegree_le (cap _) (cap _), top, top, one_mul]

theorem free_quartic (l : HLabel) (v : Params) (hn : normalized (horizontalOutput l v)) (a : ℝ) :
    ∃ w : Params, normalized (horizontalOutput l w) ∧
      project (horizontalOutput l w) = pair (projectBase (horizontalOutput l v)) a := by
  obtain ⟨lead,next⟩ := hn
  have τ := all_identity l v
  rw [next,lead,mul_one] at τ
  have cent : (quart v).coeff 3 = 0 := by linarith
  let y := horizontalOutput l v
  let s := a-y.coeff 4
  refine ⟨shift v s, ?_, ?_⟩
  · rw [all_shift]
    have high (k : Nat) (hk : 4<k) : (quart v).coeff k = 0 := coeff_eq_zero_of_natDegree_lt ((quart_jet v).cap.trans_lt hk)
    simp only [normalized,coeff_add,coeff_C_mul,high 56 (by decide),high 55 (by decide),mul_zero,add_zero,lead,next,and_self]
  · rw [all_shift]
    have hbase : projectBase (y + C s * quart v) = projectBase y := by
      apply PiLp.ext
      intro i
      change (if i.val = 50 then _ else _) = (if i.val = 50 then _ else _)
      split
      · simp [coeff_C_mul,cent]
      · have hi : (quart v).coeff (i.val+5) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((quart_jet v).cap.trans_lt (by omega))
        simp [coeff_C_mul,hi]
    change pair (projectBase (y+C s*quart v)) ((y+C s*quart v).coeff 4) = pair (projectBase y) a
    rw [hbase,coeff_add,coeff_C_mul,quart_head,mul_one]
    exact congrArg (pair (projectBase y)) (show y.coeff 4 + s = a by dsimp only [s]; abel)

theorem raw_is_cylinder : rawHorizontal = cyl horizontalBases := by
  ext z
  constructor
  · intro hz
    exact ⟨z,hz,rfl⟩
  · rintro ⟨u,⟨l,v,hn,rfl⟩,he⟩
    obtain ⟨w,hw,eq⟩ := free_quartic l v hn z.snd
    refine ⟨l,w,hw,eq.trans ?_⟩
    change projectBase (horizontalOutput l v) = z.fst at he
    rw [he]
    exact WithLp.toLp_ofLp 2 z

theorem closure_cyl (H : Set Base) : closure (cyl H) = cyl (closure H) := by
  apply Subset.antisymm
  · exact (WithLp.continuous_fst 2 Base ℝ).closure_preimage_subset H
  · intro z hz
    have hc : Continuous (fun x : Base => pair x z.snd) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ Base ℝ).symm.continuous.comp (continuous_id.prodMk continuous_const)
    have h := map_mem_closure hc hz (show MapsTo (fun x : Base => pair x z.snd) H (cyl H) from fun _ hx => hx)
    exact (show pair z.fst z.snd = z from WithLp.toLp_ofLp 2 z) ▸ h

/-- The horizontal joint closure is taken before fixing any high coordinates. -/
theorem horizontal_closed_image : closure rawHorizontal = cyl (closure horizontalBases) := by
  rw [raw_is_cylinder,closure_cyl]

#print axioms all_identity
#print axioms all_shift
#print axioms free_quartic
#print axioms horizontal_closed_image
end
end MF25.ChapterSix.HistoryJets
