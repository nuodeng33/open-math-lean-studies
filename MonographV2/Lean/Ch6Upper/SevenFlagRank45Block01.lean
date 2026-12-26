module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col1 : flag44ColumnCalc flag44Seed 1 = flag44Cols.getD 1 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow1 : flag44CheckRow 1 = true := by decide +kernel
#print axioms flag44_col1
#print axioms flag44_invrow1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col2 : flag44ColumnCalc flag44Seed 2 = flag44Cols.getD 2 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow2 : flag44CheckRow 2 = true := by decide +kernel
#print axioms flag44_col2
#print axioms flag44_invrow2
end MF25.SevenFlag
