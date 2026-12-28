module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col33 : flag44ColumnCalc flag44Seed 33 = flag44Cols.getD 33 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow33 : flag44CheckRow 33 = true := by decide +kernel
#print axioms flag44_col33
#print axioms flag44_invrow33
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col34 : flag44ColumnCalc flag44Seed 34 = flag44Cols.getD 34 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow34 : flag44CheckRow 34 = true := by decide +kernel
#print axioms flag44_col34
#print axioms flag44_invrow34
end MF25.SevenFlag
