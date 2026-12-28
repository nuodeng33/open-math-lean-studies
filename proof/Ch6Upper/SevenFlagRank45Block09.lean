module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col9 : flag44ColumnCalc flag44Seed 9 = flag44Cols.getD 9 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow9 : flag44CheckRow 9 = true := by decide +kernel
#print axioms flag44_col9
#print axioms flag44_invrow9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col10 : flag44ColumnCalc flag44Seed 10 = flag44Cols.getD 10 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow10 : flag44CheckRow 10 = true := by decide +kernel
#print axioms flag44_col10
#print axioms flag44_invrow10
end MF25.SevenFlag
