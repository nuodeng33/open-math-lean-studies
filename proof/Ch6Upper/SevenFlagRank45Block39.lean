module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col39 : flag44ColumnCalc flag44Seed 39 = flag44Cols.getD 39 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow39 : flag44CheckRow 39 = true := by decide +kernel
#print axioms flag44_col39
#print axioms flag44_invrow39
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col40 : flag44ColumnCalc flag44Seed 40 = flag44Cols.getD 40 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow40 : flag44CheckRow 40 = true := by decide +kernel
#print axioms flag44_col40
#print axioms flag44_invrow40
end MF25.SevenFlag
