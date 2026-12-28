module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col17 : flag44ColumnCalc flag44Seed 17 = flag44Cols.getD 17 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow17 : flag44CheckRow 17 = true := by decide +kernel
#print axioms flag44_col17
#print axioms flag44_invrow17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col18 : flag44ColumnCalc flag44Seed 18 = flag44Cols.getD 18 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow18 : flag44CheckRow 18 = true := by decide +kernel
#print axioms flag44_col18
#print axioms flag44_invrow18
end MF25.SevenFlag
