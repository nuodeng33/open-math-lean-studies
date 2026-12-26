module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col35 : flag44ColumnCalc flag44Seed 35 = flag44Cols.getD 35 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow35 : flag44CheckRow 35 = true := by decide +kernel
#print axioms flag44_col35
#print axioms flag44_invrow35
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col36 : flag44ColumnCalc flag44Seed 36 = flag44Cols.getD 36 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow36 : flag44CheckRow 36 = true := by decide +kernel
#print axioms flag44_col36
#print axioms flag44_invrow36
end MF25.SevenFlag
