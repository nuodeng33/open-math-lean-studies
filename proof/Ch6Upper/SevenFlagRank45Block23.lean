module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col23 : flag44ColumnCalc flag44Seed 23 = flag44Cols.getD 23 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow23 : flag44CheckRow 23 = true := by decide +kernel
#print axioms flag44_col23
#print axioms flag44_invrow23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col24 : flag44ColumnCalc flag44Seed 24 = flag44Cols.getD 24 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow24 : flag44CheckRow 24 = true := by decide +kernel
#print axioms flag44_col24
#print axioms flag44_invrow24
end MF25.SevenFlag
