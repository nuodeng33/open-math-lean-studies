module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col0 : flag44ColumnCalc flag44Seed 0 = flag44Cols.getD 0 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow0 : flag44CheckRow 0 = true := by decide +kernel
#print axioms flag44_col0
#print axioms flag44_invrow0
end MF25.SevenFlag
