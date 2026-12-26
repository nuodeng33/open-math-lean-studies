module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col13 : flag44ColumnCalc flag44Seed 13 = flag44Cols.getD 13 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow13 : flag44CheckRow 13 = true := by decide +kernel
#print axioms flag44_col13
#print axioms flag44_invrow13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col14 : flag44ColumnCalc flag44Seed 14 = flag44Cols.getD 14 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow14 : flag44CheckRow 14 = true := by decide +kernel
#print axioms flag44_col14
#print axioms flag44_invrow14
end MF25.SevenFlag
