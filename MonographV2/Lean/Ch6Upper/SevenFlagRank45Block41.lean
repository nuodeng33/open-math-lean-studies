module
public import Ch6Upper.SevenFlagRank45Data

@[expose] public section
namespace MF25.SevenFlag
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col41 : flag44ColumnCalc flag44Seed 41 = flag44Cols.getD 41 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow41 : flag44CheckRow 41 = true := by decide +kernel
#print axioms flag44_col41
#print axioms flag44_invrow41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_col42 : flag44ColumnCalc flag44Seed 42 = flag44Cols.getD 42 [] := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem flag44_invrow42 : flag44CheckRow 42 = true := by decide +kernel
#print axioms flag44_col42
#print axioms flag44_invrow42
end MF25.SevenFlag
