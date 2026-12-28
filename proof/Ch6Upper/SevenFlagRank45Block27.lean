module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col27 : flag44ColumnCalc flag44Seed 27 = flag44Cols.getD 27 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow27 : flag44CheckRow 27 = true := by decide +kernel
#print axioms flag44_col27
#print axioms flag44_invrow27
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col28 : flag44ColumnCalc flag44Seed 28 = flag44Cols.getD 28 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow28 : flag44CheckRow 28 = true := by decide +kernel
#print axioms flag44_col28
#print axioms flag44_invrow28
end MF25.SevenFlag
