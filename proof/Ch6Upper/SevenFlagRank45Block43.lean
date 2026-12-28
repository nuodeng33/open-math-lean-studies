module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col43 : flag44ColumnCalc flag44Seed 43 = flag44Cols.getD 43 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow43 : flag44CheckRow 43 = true := by decide +kernel
#print axioms flag44_col43
#print axioms flag44_invrow43
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col44 : flag44ColumnCalc flag44Seed 44 = flag44Cols.getD 44 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow44 : flag44CheckRow 44 = true := by decide +kernel
#print axioms flag44_col44
#print axioms flag44_invrow44
end MF25.SevenFlag
