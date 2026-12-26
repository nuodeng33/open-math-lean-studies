module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col15 : flag44ColumnCalc flag44Seed 15 = flag44Cols.getD 15 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow15 : flag44CheckRow 15 = true := by decide +kernel
#print axioms flag44_col15
#print axioms flag44_invrow15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col16 : flag44ColumnCalc flag44Seed 16 = flag44Cols.getD 16 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow16 : flag44CheckRow 16 = true := by decide +kernel
#print axioms flag44_col16
#print axioms flag44_invrow16
end MF25.SevenFlag
