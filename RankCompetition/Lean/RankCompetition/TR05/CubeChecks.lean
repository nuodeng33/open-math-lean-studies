module

public import RankCompetition.TR05.CubeTree

/-!
Kernel checks for the recursive binary tangent allocation. The same
subtree may be used by different allocations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

private def p0 : Cuts := .step 0 .stop .unit
private def p1 : Cuts := .step 0 .stop p0
private def p2 : Cuts := .step 1 .unit .unit
private def p3 : Cuts := .step 0 .stop p2
private def p4 : Cuts := .step 1 p1 p3
private def p5 : Cuts := .step 2 p3 p3
private def p6 : Cuts := .step 3 p4 p5
private def p7 : Cuts := .step 7 p6 p6
private def p8 : Cuts := .step 1 p1 p5
private def p9 : Cuts := .step 4 p5 p5
private def p10 : Cuts := .step 5 p8 p9
private def p11 : Cuts := .step 13 p10 p10
private def p12 : Cuts := .step 0 .stop p3
private def p13 : Cuts := .step 0 .stop p12
private def p14 : Cuts := .step 2 p13 p9
private def p15 : Cuts := .step 2 p12 p5
private def p16 : Cuts := .step 6 p15 p9
private def p17 : Cuts := .step 10 p14 p16
private def p18 : Cuts := .step 1 p0 p1
private def p19 : Cuts := .step 0 .stop p18
private def p20 : Cuts := .step 2 p19 p9
private def p21 : Cuts := .step 10 p20 p16
private def p22 : Cuts := .step 24 p17 p21
private def p23 : Cuts := .step 1 p0 p5
private def p24 : Cuts := .step 0 .stop p23
private def p25 : Cuts := .step 1 p0 p3
private def p26 : Cuts := .step 3 p25 p5
private def p27 : Cuts := .step 7 p26 p9
private def p28 : Cuts := .step 5 p24 p27
private def p29 : Cuts := .step 0 .stop p25
private def p30 : Cuts := .step 3 p29 p9
private def p31 : Cuts := .step 11 p30 p16
private def p32 : Cuts := .step 20 p28 p31
private def p33 : Cuts := .step 0 .stop p4
private def p34 : Cuts := .step 0 .stop p33
private def p35 : Cuts := .step 1 .unit p0
private def p36 : Cuts := .step 1 p0 p35
private def p37 : Cuts := .step 3 p36 p5
private def p38 : Cuts := .step 7 p37 p9
private def p39 : Cuts := .step 3 p34 p38
private def p40 : Cuts := .step 0 .stop p5
private def p41 : Cuts := .step 4 p40 p9
private def p42 : Cuts := .step 12 p41 p16
private def p43 : Cuts := .step 18 p39 p42
private def p44 : Cuts := .step 45 p32 p43
private def p45 : Cuts := .step 0 .stop p14
private def p46 : Cuts := .step 5 p23 p9
private def p47 : Cuts := .step 13 p46 p16
private def p48 : Cuts := .step 10 p45 p47
private def p49 : Cuts := .step 0 .stop p15
private def p50 : Cuts := .step 1 .unit p3
private def p51 : Cuts := .step 3 p50 p5
private def p52 : Cuts := .step 7 p51 p9
private def p53 : Cuts := .step 6 p49 p52
private def p54 : Cuts := .step 21 p53 p42
private def p55 : Cuts := .step 37 p48 p54
private def p56 : Cuts := .step 84 p55 p55
private def p57 : Cuts := .step 6 p49 p27
private def p58 : Cuts := .step 0 .stop p57
private def p59 : Cuts := .step 0 .stop p50
private def p60 : Cuts := .step 3 p59 p9
private def p61 : Cuts := .step 11 p60 p16
private def p62 : Cuts := .step 24 p17 p61
private def p63 : Cuts := .step 21 p58 p62
private def p64 : Cuts := .step 0 .stop p41
private def p65 : Cuts := .step 12 p64 p47
private def p66 : Cuts := .step 39 p65 p54
private def p67 : Cuts := .step 70 p63 p66
private def p68 : Cuts := .step 0 .stop p51
private def p69 : Cuts := .step 7 p68 p16
private def p70 : Cuts := .step 0 .stop p69
private def p71 : Cuts := .step 0 .stop p9
private def p72 : Cuts := .step 8 p71 p52
private def p73 : Cuts := .step 23 p72 p61
private def p74 : Cuts := .step 21 p70 p73
private def p75 : Cuts := .step 1 .unit p5
private def p76 : Cuts := .step 5 p75 p9
private def p77 : Cuts := .step 13 p76 p16
private def p78 : Cuts := .step 12 p64 p77
private def p79 : Cuts := .step 39 p78 p54
private def p80 : Cuts := .step 69 p74 p79
private def p81 : Cuts := .step 156 p67 p80
private def p82 : Cuts := .step 0 .stop p13
private def p83 : Cuts := .step 2 p82 p52
private def p84 : Cuts := .step 17 p83 p42
private def p85 : Cuts := .step 0 .stop p84
private def p86 : Cuts := .step 8 p9 p9
private def p87 : Cuts := .step 0 .stop p86
private def p88 : Cuts := .step 16 p87 p42
private def p89 : Cuts := .step 42 p88 p54
private def p90 : Cuts := .step 43 p85 p89
private def p91 : Cuts := .step 0 .stop p61
private def p92 : Cuts := .step 7 p68 p52
private def p93 : Cuts := .step 22 p92 p42
private def p94 : Cuts := .step 25 p91 p93
private def p95 : Cuts := .step 73 p94 p79
private def p96 : Cuts := .step 132 p90 p95
private def p97 : Cuts := .step 17 p83 p31
private def p98 : Cuts := .step 0 .stop p97
private def p99 : Cuts := .step 0 .stop p75
private def p100 : Cuts := .step 5 p99 p52
private def p101 : Cuts := .step 20 p100 p42
private def p102 : Cuts := .step 43 p84 p101
private def p103 : Cuts := .step 42 p98 p102
private def p104 : Cuts := .step 25 p91 p73
private def p105 : Cuts := .step 73 p104 p79
private def p106 : Cuts := .step 131 p103 p105
private def p107 : Cuts := .step 291 p96 p106

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem blocked_7 :
    Fits 7 (spares 7 0) 14 ∧
    finrank ℝ (fixed 7 (spares 7 0)) = 15 := by
  refine ⟨Cuts.fits p7 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_8 :
    Fits 8 (spares 8 0) 26 ∧
    finrank ℝ (fixed 8 (spares 8 0)) = 17 := by
  refine ⟨Cuts.fits p11 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_9 :
    Fits 9 (spares 9 1) 48 ∧
    finrank ℝ (fixed 9 (spares 9 1)) = 29 := by
  refine ⟨Cuts.fits p22 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_10 :
    Fits 10 (spares 10 2) 89 ∧
    finrank ℝ (fixed 10 (spares 10 2)) = 43 := by
  refine ⟨Cuts.fits p44 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_11 :
    Fits 11 (spares 11 0) 168 ∧
    finrank ℝ (fixed 11 (spares 11 0)) = 23 := by
  refine ⟨Cuts.fits p56 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_12 :
    Fits 12 (spares 12 2) 311 ∧
    finrank ℝ (fixed 12 (spares 12 2)) = 51 := by
  refine ⟨Cuts.fits p81 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem blocked_13 :
    Fits 13 (spares 13 2) 581 ∧
    finrank ℝ (fixed 13 (spares 13 2)) = 55 := by
  refine ⟨Cuts.fits p107 (by decide +kernel),?_⟩
  rw [fixed_eq (by decide +kernel) (by decide +kernel)]
  decide +kernel

end RankCompetition.TR05.Binary
