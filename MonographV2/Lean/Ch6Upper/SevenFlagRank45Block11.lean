module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col11 : flag44ColumnCalc flag44Seed 11 = flag44Cols.getD 11 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow11 : flag44CheckRow 11 = true := by decide +kernel
#print axioms flag44_col11
#print axioms flag44_invrow11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col12 : flag44ColumnCalc flag44Seed 12 = flag44Cols.getD 12 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow12 : flag44CheckRow 12 = true := by decide +kernel
#print axioms flag44_col12
#print axioms flag44_invrow12
end MF25.SevenFlag
