module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col21 : flag44ColumnCalc flag44Seed 21 = flag44Cols.getD 21 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow21 : flag44CheckRow 21 = true := by decide +kernel
#print axioms flag44_col21
#print axioms flag44_invrow21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col22 : flag44ColumnCalc flag44Seed 22 = flag44Cols.getD 22 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow22 : flag44CheckRow 22 = true := by decide +kernel
#print axioms flag44_col22
#print axioms flag44_invrow22
end MF25.SevenFlag
