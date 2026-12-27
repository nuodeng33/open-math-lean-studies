module

public import RankCompetition.NR01.GaleTenRowTest

/-!
# Coverage of all ordered angle tuples
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

private theorem row0 : sweep 0 := by decide +kernel
private theorem row1 : sweep 1 := by decide +kernel
private theorem row2 : sweep 2 := by decide +kernel
private theorem row3 : sweep 3 := by decide +kernel
private theorem row4 : sweep 4 := by decide +kernel
private theorem row5 : sweep 5 := by decide +kernel
private theorem row6 : sweep 6 := by decide +kernel
private theorem row7 : sweep 7 := by decide +kernel
private theorem row8 : sweep 8 := by decide +kernel
private theorem row9 : sweep 9 := by decide +kernel
private theorem row10 : sweep 10 := by decide +kernel
private theorem row11 : sweep 11 := by decide +kernel
private theorem row12 : sweep 12 := by decide +kernel
private theorem row13 : sweep 13 := by decide +kernel
private theorem row14 : sweep 14 := by decide +kernel
private theorem row15 : sweep 15 := by decide +kernel
private theorem row16 : sweep 16 := by decide +kernel
private theorem row17 : sweep 17 := by decide +kernel
private theorem row18 : sweep 18 := by decide +kernel
private theorem row19 : sweep 19 := by decide +kernel
private theorem row20 : sweep 20 := by decide +kernel
private theorem row21 : sweep 21 := by decide +kernel
private theorem row22 : sweep 22 := by decide +kernel
private theorem row23 : sweep 23 := by decide +kernel
private theorem row24 : sweep 24 := by decide +kernel
private theorem row25 : sweep 25 := by decide +kernel
private theorem row26 : sweep 26 := by decide +kernel
private theorem row27 : sweep 27 := by decide +kernel
private theorem row28 : sweep 28 := by decide +kernel
private theorem row29 : sweep 29 := by decide +kernel
private theorem row30 : sweep 30 := by decide +kernel
private theorem row31 : sweep 31 := by decide +kernel
private theorem row32 : sweep 32 := by decide +kernel
private theorem row33 : sweep 33 := by decide +kernel
private theorem row34 : sweep 34 := by decide +kernel
private theorem row35 : sweep 35 := by decide +kernel
private theorem row36 : sweep 36 := by decide +kernel
private theorem row37 : sweep 37 := by decide +kernel
private theorem row38 : sweep 38 := by decide +kernel
private theorem row39 : sweep 39 := by decide +kernel

theorem swept {q : ℕ} (h : q < 40) : sweep q := by
  by_cases h0 : q = 0
  · exact h0.symm ▸ row0
  by_cases h1 : q = 1
  · exact h1.symm ▸ row1
  by_cases h2 : q = 2
  · exact h2.symm ▸ row2
  by_cases h3 : q = 3
  · exact h3.symm ▸ row3
  by_cases h4 : q = 4
  · exact h4.symm ▸ row4
  by_cases h5 : q = 5
  · exact h5.symm ▸ row5
  by_cases h6 : q = 6
  · exact h6.symm ▸ row6
  by_cases h7 : q = 7
  · exact h7.symm ▸ row7
  by_cases h8 : q = 8
  · exact h8.symm ▸ row8
  by_cases h9 : q = 9
  · exact h9.symm ▸ row9
  by_cases h10 : q = 10
  · exact h10.symm ▸ row10
  by_cases h11 : q = 11
  · exact h11.symm ▸ row11
  by_cases h12 : q = 12
  · exact h12.symm ▸ row12
  by_cases h13 : q = 13
  · exact h13.symm ▸ row13
  by_cases h14 : q = 14
  · exact h14.symm ▸ row14
  by_cases h15 : q = 15
  · exact h15.symm ▸ row15
  by_cases h16 : q = 16
  · exact h16.symm ▸ row16
  by_cases h17 : q = 17
  · exact h17.symm ▸ row17
  by_cases h18 : q = 18
  · exact h18.symm ▸ row18
  by_cases h19 : q = 19
  · exact h19.symm ▸ row19
  by_cases h20 : q = 20
  · exact h20.symm ▸ row20
  by_cases h21 : q = 21
  · exact h21.symm ▸ row21
  by_cases h22 : q = 22
  · exact h22.symm ▸ row22
  by_cases h23 : q = 23
  · exact h23.symm ▸ row23
  by_cases h24 : q = 24
  · exact h24.symm ▸ row24
  by_cases h25 : q = 25
  · exact h25.symm ▸ row25
  by_cases h26 : q = 26
  · exact h26.symm ▸ row26
  by_cases h27 : q = 27
  · exact h27.symm ▸ row27
  by_cases h28 : q = 28
  · exact h28.symm ▸ row28
  by_cases h29 : q = 29
  · exact h29.symm ▸ row29
  by_cases h30 : q = 30
  · exact h30.symm ▸ row30
  by_cases h31 : q = 31
  · exact h31.symm ▸ row31
  by_cases h32 : q = 32
  · exact h32.symm ▸ row32
  by_cases h33 : q = 33
  · exact h33.symm ▸ row33
  by_cases h34 : q = 34
  · exact h34.symm ▸ row34
  by_cases h35 : q = 35
  · exact h35.symm ▸ row35
  by_cases h36 : q = 36
  · exact h36.symm ▸ row36
  by_cases h37 : q = 37
  · exact h37.symm ▸ row37
  by_cases h38 : q = 38
  · exact h38.symm ▸ row38
  by_cases h39 : q = 39
  · exact h39.symm ▸ row39
  omega

end RankCompetition.NR01.Odd.Ten.Forty.Check
