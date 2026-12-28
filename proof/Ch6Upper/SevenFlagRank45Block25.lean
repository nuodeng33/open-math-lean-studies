module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col25 : flag44ColumnCalc flag44Seed 25 = flag44Cols.getD 25 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow25 : flag44CheckRow 25 = true := by decide +kernel
#print axioms flag44_col25
#print axioms flag44_invrow25
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col26 : flag44ColumnCalc flag44Seed 26 = flag44Cols.getD 26 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow26 : flag44CheckRow 26 = true := by decide +kernel
#print axioms flag44_col26
#print axioms flag44_invrow26
end MF25.SevenFlag
