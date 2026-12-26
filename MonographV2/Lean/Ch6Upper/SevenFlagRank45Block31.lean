module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col31 : flag44ColumnCalc flag44Seed 31 = flag44Cols.getD 31 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow31 : flag44CheckRow 31 = true := by decide +kernel
#print axioms flag44_col31
#print axioms flag44_invrow31
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col32 : flag44ColumnCalc flag44Seed 32 = flag44Cols.getD 32 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow32 : flag44CheckRow 32 = true := by decide +kernel
#print axioms flag44_col32
#print axioms flag44_invrow32
end MF25.SevenFlag
