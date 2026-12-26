module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col29 : flag44ColumnCalc flag44Seed 29 = flag44Cols.getD 29 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow29 : flag44CheckRow 29 = true := by decide +kernel
#print axioms flag44_col29
#print axioms flag44_invrow29
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col30 : flag44ColumnCalc flag44Seed 30 = flag44Cols.getD 30 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow30 : flag44CheckRow 30 = true := by decide +kernel
#print axioms flag44_col30
#print axioms flag44_invrow30
end MF25.SevenFlag
