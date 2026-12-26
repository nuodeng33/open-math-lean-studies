module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col37 : flag44ColumnCalc flag44Seed 37 = flag44Cols.getD 37 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow37 : flag44CheckRow 37 = true := by decide +kernel
#print axioms flag44_col37
#print axioms flag44_invrow37
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col38 : flag44ColumnCalc flag44Seed 38 = flag44Cols.getD 38 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow38 : flag44CheckRow 38 = true := by decide +kernel
#print axioms flag44_col38
#print axioms flag44_invrow38
end MF25.SevenFlag
