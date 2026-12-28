module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col19 : flag44ColumnCalc flag44Seed 19 = flag44Cols.getD 19 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow19 : flag44CheckRow 19 = true := by decide +kernel
#print axioms flag44_col19
#print axioms flag44_invrow19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col20 : flag44ColumnCalc flag44Seed 20 = flag44Cols.getD 20 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow20 : flag44CheckRow 20 = true := by decide +kernel
#print axioms flag44_col20
#print axioms flag44_invrow20
end MF25.SevenFlag
