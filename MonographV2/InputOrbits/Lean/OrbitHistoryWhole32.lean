import OrbitHistoryCore

namespace MF25.FullOrbit.History.Whole32
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def source : Mat 32 32 := columns ⟨2,[
   12297829382473034411,
   12297829382473034666,
   12297829382473099946,
   12297829382489811626,
   12297829386768001706,
   12297830486279629482,
   12298111956961372842,
   12370168451487673002,
   12297829382473034414,
   12297829382473035434,
   12297829382540143274,
   12297829399720012458,
   12297833797699414698,
   12587185658531588778,
   12297829399586055854,
   12584938239651654314,
   12297829382473034426,
   12297829382474082986,
   12297829382741469866,
   12297829451460946602,
   12302350574286449322,
   13455254486707251882,
   12297829450925120186,
   12302315458366450346,
   12297829382473034474,
   12297829382473050794,
   12297829383546776234,
   12297829658424683178,
   12297900026095119018,
   16927529799409904298,
   12297829656281377514,
   16891571097330952874]⟩

private def moves : Fin 32 → Fin 32 := ![0, 4, 8, 12, 16, 20, 24, 28, 16, 20, 13, 17, 21, 25, 20, 29, 16, 25, 20, 20, 22, 26, 24, 30, 26, 28, 29, 29, 30, 29, 30, 31]
private def L : Packed := ⟨2,[
   12297829382473034411,
   12297829382473034414,
   12297829382473034426,
   12297829382473034474,
   12297829382473034662,
   12297829382473035434,
   12297829382473038506,
   12297829382473050794,
   12297829382473099678,
   12297829382473295530,
   12297829382474082986,
   12297829382477228714,
   12297829382489811562,
   12297829382539094698,
   12297829382741207722,
   12297829383480715946,
   12297829386767936186,
   12297829399582649002,
   12297829450924075690,
   12297829588631464618,
   12297830207106755242,
   12297832955869047530,
   12297846150025353898,
   12297896177821198954,
   12298089691867687530,
   12298955265204185770,
   12302068273602276010,
   12311604888779532970,
   12368690725035616938,
   12568045360115264170,
   13379819175773121194,
   17179731378542652074]⟩
private def U : Packed := ⟨3,[
   45273235722436764339167971621,
   45273235722436768737231259948,
   45273235796224022108982888804,
   46511180484088627483712310052,
   45273235722436759941104720164,
   45273235722436759941255973156,
   45273235648649788044332124452,
   44035333462083247021432654116,
   45273235648649510967416342820,
   45273235722436773135126776100,
   45273236386521833588514769188,
   46511175761722113905050929444,
   44035290960784936447715199268,
   45273235058351691251194153252,
   45273235058516102874162940196,
   53941536744613668001206651172,
   45273235796224022108982888740,
   44035296347236422517626390820,
   45273237050584323247746205988,
   36629415447965263898399099172,
   53917054743538474084218325284,
   37867362063659021638829230372,
   36629416185979142034857019684,
   62601972517834755342349781284,
   52679110571029499793772792100,
   47749078022075661931804510500,
   27961115754100370900081854756,
   44168277523308993273486526756,
   34112432555754507798280554788,
   55022013531809134003998574884,
   46511175761722144614067095844,
   65080276351002848737553959204]⟩

private theorem row0 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 0 j = upper (n:=32) U 0 j := by decide +kernel
private theorem row1 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 1 j = upper (n:=32) U 1 j := by decide +kernel
private theorem row2 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 2 j = upper (n:=32) U 2 j := by decide +kernel
private theorem row3 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 3 j = upper (n:=32) U 3 j := by decide +kernel
private theorem row4 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 4 j = upper (n:=32) U 4 j := by decide +kernel
private theorem row5 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 5 j = upper (n:=32) U 5 j := by decide +kernel
private theorem row6 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 6 j = upper (n:=32) U 6 j := by decide +kernel
private theorem row7 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 7 j = upper (n:=32) U 7 j := by decide +kernel
private theorem row8 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 8 j = upper (n:=32) U 8 j := by decide +kernel
private theorem row9 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 9 j = upper (n:=32) U 9 j := by decide +kernel
private theorem row10 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 10 j = upper (n:=32) U 10 j := by decide +kernel
private theorem row11 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 11 j = upper (n:=32) U 11 j := by decide +kernel
private theorem row12 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 12 j = upper (n:=32) U 12 j := by decide +kernel
private theorem row13 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 13 j = upper (n:=32) U 13 j := by decide +kernel
private theorem row14 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 14 j = upper (n:=32) U 14 j := by decide +kernel
private theorem row15 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 15 j = upper (n:=32) U 15 j := by decide +kernel
private theorem row16 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 16 j = upper (n:=32) U 16 j := by decide +kernel
private theorem row17 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 17 j = upper (n:=32) U 17 j := by decide +kernel
private theorem row18 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 18 j = upper (n:=32) U 18 j := by decide +kernel
private theorem row19 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 19 j = upper (n:=32) U 19 j := by decide +kernel
private theorem row20 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 20 j = upper (n:=32) U 20 j := by decide +kernel
private theorem row21 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 21 j = upper (n:=32) U 21 j := by decide +kernel
private theorem row22 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 22 j = upper (n:=32) U 22 j := by decide +kernel
private theorem row23 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 23 j = upper (n:=32) U 23 j := by decide +kernel
private theorem row24 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 24 j = upper (n:=32) U 24 j := by decide +kernel
private theorem row25 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 25 j = upper (n:=32) U 25 j := by decide +kernel
private theorem row26 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 26 j = upper (n:=32) U 26 j := by decide +kernel
private theorem row27 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 27 j = upper (n:=32) U 27 j := by decide +kernel
private theorem row28 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 28 j = upper (n:=32) U 28 j := by decide +kernel
private theorem row29 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 29 j = upper (n:=32) U 29 j := by decide +kernel
private theorem row30 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 30 j = upper (n:=32) U 30 j := by decide +kernel
private theorem row31 : ∀ j : Fin 32, (lower (n:=32) L * tune moves source) 31 j = upper (n:=32) U 31 j := by decide +kernel

private theorem eliminate : lower L * tune moves source = upper U := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j
  · exact row22 j
  · exact row23 j
  · exact row24 j
  · exact row25 j
  · exact row26 j
  · exact row27 j
  · exact row28 j
  · exact row29 j
  · exact row30 j
  · exact row31 j

theorem determinant : source.det = -8 :=
  determinant_of_rows source moves L U (-8) eliminate (by decide +kernel) (by decide +kernel)

#print axioms determinant
end MF25.FullOrbit.History.Whole32
