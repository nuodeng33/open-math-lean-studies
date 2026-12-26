module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col7 : flag44ColumnCalc flag44Seed 7 = flag44Cols.getD 7 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow7 : flag44CheckRow 7 = true := by decide +kernel
#print axioms flag44_col7
#print axioms flag44_invrow7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col8 : flag44ColumnCalc flag44Seed 8 = flag44Cols.getD 8 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow8 : flag44CheckRow 8 = true := by decide +kernel
#print axioms flag44_col8
#print axioms flag44_invrow8
end MF25.SevenFlag
