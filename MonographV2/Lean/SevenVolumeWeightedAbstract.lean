import Mathlib.Tactic
namespace ChapterSixVolume
def weightedGroup1Of (f : Nat→Nat) : Nat := 1*f 1 + 7*f 2 + 19*f 3 + 37*f 4 + 61*f 5 + 91*f 6
theorem weightedGroup1_abstract (f : Nat→Nat) (h1 : f 1 = 232749026508378251) (h2 : f 2 = 234945983149048402) (h3 : f 3 = 237215619332346302) (h4 : f 4 = 239557504695704755) (h5 : f 5 = 241976460358852985) (h6 : f 6 = 244473134958772541) : weightedGroup1Of f = 52255714712745706054 := by
  unfold weightedGroup1Of
  rw [h1, h2, h3, h4, h5, h6]
#print axioms weightedGroup1_abstract
def weightedGroup2Of (f : Nat→Nat) : Nat := 127*f 7 + 169*f 8 + 217*f 9 + 271*f 10 + 331*f 11 + 397*f 12
theorem weightedGroup2_abstract (f : Nat→Nat) (h7 : f 7 = 247054989301344814) (h8 : f 8 = 249721478202350088) (h9 : f 9 = 252477352993549367) (h10 : f 10 = 255329024255815235) (h11 : f 11 = 258278201068060051) (h12 : f 12 = 261331199196719130) : weightedGroup2Of f = 386799235265019469065 := by
  unfold weightedGroup2Of
  rw [h7, h8, h9, h10, h11, h12]
#print axioms weightedGroup2_abstract
def weightedGroup3Of (f : Nat→Nat) : Nat := 469*f 13 + 547*f 14 + 631*f 15 + 721*f 16 + 817*f 17 + 919*f 18
theorem weightedGroup3_abstract (f : Nat→Nat) (h13 : f 13 = 264491410631468307) (h14 : f 14 = 267762729484361682) (h15 : f 15 = 271156728160313484) (h16 : f 16 = 274674842253879089) (h17 : f 17 = 278320143165843788) (h18 : f 18 = 282105777632160006) : weightedGroup3Of f = 1126295907958758527920 := by
  unfold weightedGroup3Of
  rw [h13, h14, h15, h16, h17, h18]
#print axioms weightedGroup3_abstract
def weightedGroup4Of (f : Nat→Nat) : Nat := 1027*f 19 + 1141*f 20 + 1261*f 21 + 1387*f 22 + 1519*f 23 + 1657*f 24
theorem weightedGroup4_abstract (f : Nat→Nat) (h19 : f 19 = 286030165262421496) (h20 : f 20 = 290103722136089285) (h21 : f 21 = 294333567944292852) (h22 : f 22 = 298724584183051135) (h23 : f 23 = 303299357747822761) (h24 : f 24 = 308058408418356311) : weightedGroup4Of f = 2381411461289589142480 := by
  unfold weightedGroup4Of
  rw [h19, h20, h21, h22, h23, h24]
#print axioms weightedGroup4_abstract
end ChapterSixVolume
