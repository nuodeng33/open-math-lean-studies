module
public import Ch6Upper.Ch6SevenFlagStage7Part6

@[expose] public section

namespace MF25.SevenFlag
open Finset
set_option maxRecDepth 20000

theorem step6_join : (step6_0_out ++ step6_1_out ++ step6_2_out ++ step6_3_out ++ step6_4_out ++ step6_5_out ++ step6_6_out ++ step6_7_out ++ step6_8_out ++ step6_9_out ++ step6_10_out ++ step6_11_out ++ step6_12_out ++ step6_13_out ++ step6_14_out ++ step6_15_out ++ step6_16_out ++ step6_17_out ++ step6_18_out ++ step6_19_out ++ step6_20_out ++ step6_21_out ++ step6_22_out ++ step6_23_out ++ step6_24_out ++ step6_25_out) = snap7 := rfl

theorem step6_all_eq : snap6.flatMap lNext = snap7 := by
  simp only [snap6, List.flatMap_append, step6_0_eq, step6_1_eq, step6_2_eq, step6_3_eq, step6_4_eq, step6_5_eq, step6_6_eq, step6_7_eq, step6_8_eq, step6_9_eq, step6_10_eq, step6_11_eq, step6_12_eq, step6_13_eq, step6_14_eq, step6_15_eq, step6_16_eq, step6_17_eq, step6_18_eq, step6_19_eq, step6_20_eq, step6_21_eq, step6_22_eq, step6_23_eq, step6_24_eq, step6_25_eq]; exact step6_join

theorem snap7_eq : lStates 7 = snap7 :=
  (congrArg (fun l : List LState => l.flatMap lNext) snap6_eq).trans step6_all_eq

end MF25.SevenFlag
