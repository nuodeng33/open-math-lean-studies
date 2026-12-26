module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col3 : flag44ColumnCalc flag44Seed 3 = flag44Cols.getD 3 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow3 : flag44CheckRow 3 = true := by decide +kernel
#print axioms flag44_col3
#print axioms flag44_invrow3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col4 : flag44ColumnCalc flag44Seed 4 = flag44Cols.getD 4 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow4 : flag44CheckRow 4 = true := by decide +kernel
#print axioms flag44_col4
#print axioms flag44_invrow4
end MF25.SevenFlag
