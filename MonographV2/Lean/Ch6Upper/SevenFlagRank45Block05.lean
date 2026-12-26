module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col5 : flag44ColumnCalc flag44Seed 5 = flag44Cols.getD 5 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow5 : flag44CheckRow 5 = true := by decide +kernel
#print axioms flag44_col5
#print axioms flag44_invrow5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col6 : flag44ColumnCalc flag44Seed 6 = flag44Cols.getD 6 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow6 : flag44CheckRow 6 = true := by decide +kernel
#print axioms flag44_col6
#print axioms flag44_invrow6
end MF25.SevenFlag
