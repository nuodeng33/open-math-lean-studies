module
public import Hist56.Cuts
import all Mathlib.Data.List.Sort

@[expose] public section

-- GuidedBundle035_0.lean
section
namespace MF25.ChapterSix.Table56
namespace GP67
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,6,10} 10 10 20 ≤ 8 := (cost_basic {0,1,2,4,6,10} 10 10 20).trans (by decide +kernel)
theorem C2 : cash [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,4,6,10}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,4,6,10,20} 6 6 12 ≤ 5 := (cost_cut {0,1,2,4,6,10,20} 6 6 12 10 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(6,6,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F2
theorem T6_217 : sieve roster 2 [(6,6,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem C4 : cash [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F3 : fee56 {0,1,2,4,6,10,20} 10 2 12 ≤ 4 := (cost_cut {0,1,2,4,6,10,20} 10 2 12 4 (by decide +kernel)).trans (by decide +kernel)
theorem C5 : cash [(10,2,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C4 F3
theorem T6_218 : sieve roster 2 [(10,2,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,10,20} 10 10 11 ≤ 5 := (cost_basic {0,1,2,4,6,10,20} 10 10 11).trans (by decide +kernel)
theorem C6 : cash [(10,10,11),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F4
theorem T6_221 : sieve roster 2 [(10,10,11),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,10,20} 20 1 21 ≤ 4 := (cost_cut {0,1,2,4,6,10,20} 20 1 21 2 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(20,1,21),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C4 F5
theorem T6_225 : sieve roster 2 [(20,1,21),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,10,20} 20 2 22 ≤ 5 := (cost_cut {0,1,2,4,6,10,20} 20 2 22 4 (by decide +kernel)).trans (by decide +kernel)
theorem C8 : cash [(20,2,22),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F6
theorem T6_226 : sieve roster 2 [(20,2,22),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,10,20} 10 4 14 ≤ 6 := (cost_basic {0,1,2,4,6,10,20} 10 4 14).trans (by decide +kernel)
theorem C9 : cash [(10,4,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F7
theorem F8 : fee56 {0,1,2,4,6,10,14,20} 20 14 34 ≤ 11 := (cost_basic {0,1,2,4,6,10,14,20} 20 14 34).trans (by decide +kernel)
theorem C10 : cash [(20,14,34),(10,4,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,20}) (by decide +kernel) C9 F8
theorem T7_692 : sieve roster 1 [(20,14,34),(10,4,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,6,10,20} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,20} 10 6 16).trans (by decide +kernel)
theorem C11 : cash [(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F9
theorem F10 : fee56 {0,1,2,4,6,10,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,20} 16 16 32).trans (by decide +kernel)
theorem C12 : cash [(16,16,32),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F10
theorem T7_694 : sieve roster 1 [(16,16,32),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,6,10,16,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,6,10,16,20} 20 10 30).trans (by decide +kernel)
theorem C13 : cash [(20,10,30),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F11
theorem T7_695 : sieve roster 1 [(20,10,30),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,6,10,20} 10 10 12 ≤ 6 := (cost_basic {0,1,2,4,6,10,20} 10 10 12).trans (by decide +kernel)
theorem C14 : cash [(10,10,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F12
theorem F13 : fee56 {0,1,2,4,6,10,12,20} 20 12 32 ≤ 11 := (cost_basic {0,1,2,4,6,10,12,20} 20 12 32).trans (by decide +kernel)
theorem C15 : cash [(20,12,32),(10,10,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,12,20}) (by decide +kernel) C14 F13
theorem T7_699 : sieve roster 1 [(20,12,32),(10,10,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,6,10,20} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,6,10,20} 10 10 14).trans (by decide +kernel)
theorem C16 : cash [(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F14
theorem F15 : fee56 {0,1,2,4,6,10,14,20} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,10,14,20} 14 14 28).trans (by decide +kernel)
theorem C17 : cash [(14,14,28),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,20}) (by decide +kernel) C16 F15
theorem T7_701 : sieve roster 1 [(14,14,28),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,6,10,14,20} 20 10 30 ≤ 10 := (cost_basic {0,1,2,4,6,10,14,20} 20 10 30).trans (by decide +kernel)
theorem C18 : cash [(20,10,30),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,14,20}) (by decide +kernel) C16 F16
theorem T7_702 : sieve roster 1 [(20,10,30),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,10,20} 20 4 24 ≤ 7 := (cost_basic {0,1,2,4,6,10,20} 20 4 24).trans (by decide +kernel)
theorem C19 : cash [(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F17
theorem F18 : fee56 {0,1,2,4,6,10,20,24} 20 20 40 ≤ 10 := (cost_basic {0,1,2,4,6,10,20,24} 20 20 40).trans (by decide +kernel)
theorem C20 : cash [(20,20,40),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,24}) (by decide +kernel) C19 F18
theorem T7_712 : sieve roster 1 [(20,20,40),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C20 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,6,10,20,24} 24 10 34 ≤ 10 := (cost_basic {0,1,2,4,6,10,20,24} 24 10 34).trans (by decide +kernel)
theorem C21 : cash [(24,10,34),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,24}) (by decide +kernel) C19 F19
theorem T7_713 : sieve roster 1 [(24,10,34),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,6,10,20} 20 6 26 ≤ 8 := (cost_basic {0,1,2,4,6,10,20} 20 6 26).trans (by decide +kernel)
theorem C22 : cash [(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F20
theorem F21 : fee56 {0,1,2,4,6,10,20,26} 20 10 30 ≤ 9 := (cost_basic {0,1,2,4,6,10,20,26} 20 10 30).trans (by decide +kernel)
theorem C23 : cash [(20,10,30),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,26}) (by decide +kernel) C22 F21
theorem T7_716 : sieve roster 1 [(20,10,30),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,6,10,20,26} 26 6 32 ≤ 9 := (cost_basic {0,1,2,4,6,10,20,26} 26 6 32).trans (by decide +kernel)
theorem C24 : cash [(26,6,32),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,26}) (by decide +kernel) C22 F22
theorem T7_718 : sieve roster 1 [(26,6,32),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem C25 : cash [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F23 : fee56 {0,1,2,4,6,10,20,30} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,30} 10 10 14).trans (by decide +kernel)
theorem C26 : cash [(10,10,14),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F23
theorem T7_722 : sieve roster 1 [(10,10,14),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F24 : fee56 {0,1,2,4,6,10,20,30} 10 10 15 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,30} 10 10 15).trans (by decide +kernel)
theorem C27 : cash [(10,10,15),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F24
theorem T7_723 : sieve roster 1 [(10,10,15),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,6,10,20} 20 10 30 ≤ 9 := (cost_basic {0,1,2,4,6,10,20} 20 10 30).trans (by decide +kernel)
theorem C28 : cash [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F25
theorem F26 : fee56 {0,1,2,4,6,10,20,30} 10 10 16 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 10 10 16).trans (by decide +kernel)
theorem C29 : cash [(10,10,16),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F26
theorem T7_724 : sieve roster 1 [(10,10,16),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,6,10,20,30} 10 10 17 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 10 10 17).trans (by decide +kernel)
theorem C30 : cash [(10,10,17),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F27
theorem T7_725 : sieve roster 1 [(10,10,17),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,6,10,20,30} 10 10 18 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 10 10 18).trans (by decide +kernel)
theorem C31 : cash [(10,10,18),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F28
theorem T7_726 : sieve roster 1 [(10,10,18),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,6,10,20,30} 10 10 19 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 10 10 19).trans (by decide +kernel)
theorem C32 : cash [(10,10,19),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F29
theorem T7_727 : sieve roster 1 [(10,10,19),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,6,10,20,30} 20 6 26 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 20 6 26).trans (by decide +kernel)
theorem C33 : cash [(20,6,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F30
theorem T7_728 : sieve roster 1 [(20,6,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,6,10,20,30} 20 10 14 ≤ 4 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 14).trans (by decide +kernel)
theorem C34 : cash [(20,10,14),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F31
theorem T7_729 : sieve roster 1 [(20,10,14),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,6,10,20,30} 20 10 15 ≤ 4 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 15).trans (by decide +kernel)
theorem C35 : cash [(20,10,15),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F32
theorem T7_730 : sieve roster 1 [(20,10,15),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,6,10,20,30} 20 10 16 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 16).trans (by decide +kernel)
theorem C36 : cash [(20,10,16),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F33
theorem T7_731 : sieve roster 1 [(20,10,16),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,6,10,20,30} 20 10 17 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 17).trans (by decide +kernel)
theorem C37 : cash [(20,10,17),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F34
theorem T7_732 : sieve roster 1 [(20,10,17),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,6,10,20,30} 20 10 18 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 18).trans (by decide +kernel)
theorem C38 : cash [(20,10,18),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F35
theorem T7_733 : sieve roster 1 [(20,10,18),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,6,10,20,30} 20 10 19 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 19).trans (by decide +kernel)
theorem C39 : cash [(20,10,19),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F36
theorem T7_734 : sieve roster 1 [(20,10,19),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,6,10,20,30} 20 10 21 ≤ 6 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 21).trans (by decide +kernel)
theorem C40 : cash [(20,10,21),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F37
theorem T7_735 : sieve roster 1 [(20,10,21),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,6,10,20,30} 20 10 22 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 22).trans (by decide +kernel)
theorem C41 : cash [(20,10,22),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F38
theorem T7_736 : sieve roster 1 [(20,10,22),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,6,10,20,30} 20 10 23 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 23).trans (by decide +kernel)
theorem C42 : cash [(20,10,23),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C25 F39
theorem T7_737 : sieve roster 1 [(20,10,23),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,4,6,10,20,30} 20 10 24 ≤ 8 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 24).trans (by decide +kernel)
theorem C43 : cash [(20,10,24),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F40
theorem T7_738 : sieve roster 1 [(20,10,24),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,6,10,20,30} 20 10 25 ≤ 8 := (cost_forced {0,1,2,4,6,10,20,30} 20 10 25).trans (by decide +kernel)
theorem C44 : cash [(20,10,25),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F41
theorem T7_739 : sieve roster 1 [(20,10,25),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem B0 : gpK [(20,10,27),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 27 [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_741 : sieve roster 1 [(20,10,27),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(20,10,28),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 28 [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_742 : sieve roster 1 [(20,10,28),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(20,10,29),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 20 10 29 [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_743 : sieve roster 1 [(20,10,29),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem F42 : fee56 {0,1,2,4,6,10,20,30} 30 4 34 ≤ 8 := (cost_basic {0,1,2,4,6,10,20,30} 30 4 34).trans (by decide +kernel)
theorem C45 : cash [(30,4,34),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F42
theorem T7_745 : sieve roster 1 [(30,4,34),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,6,10,20} 20 20 40 ≤ 10 := (cost_basic {0,1,2,4,6,10,20} 20 20 40).trans (by decide +kernel)
theorem C46 : cash [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,6,10,20}) (by decide +kernel) C2 F43
theorem F44 : fee56 {0,1,2,4,6,10,20,40} 10 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,10,20,40} 10 6 16).trans (by decide +kernel)
theorem C47 : cash [(10,6,16),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C46 F44
theorem T7_750 : sieve roster 1 [(10,6,16),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem C48 : cash [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F45 : fee56 {0,1,2,4,6,10,20,40} 10 10 13 ≤ 6 := (cost_forced {0,1,2,4,6,10,20,40} 10 10 13).trans (by decide +kernel)
theorem C49 : cash [(10,10,13),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F45
theorem T7_751 : sieve roster 1 [(10,10,13),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,6,10,20,40} 10 10 14 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,40} 10 10 14).trans (by decide +kernel)
theorem C50 : cash [(10,10,14),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C46 F46
theorem T7_752 : sieve roster 1 [(10,10,14),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,6,10,20,40} 10 10 15 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,40} 10 10 15).trans (by decide +kernel)
theorem C51 : cash [(10,10,15),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C46 F47
theorem T7_753 : sieve roster 1 [(10,10,15),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem B3 : gpK [(10,10,17),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 17 [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_755 : sieve roster 1 [(10,10,17),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(10,10,18),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 18 [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_756 : sieve roster 1 [(10,10,18),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(10,10,19),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 10 10 19 [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_757 : sieve roster 1 [(10,10,19),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem F48 : fee56 {0,1,2,4,6,10,20,40} 20 4 24 ≤ 7 := (cost_basic {0,1,2,4,6,10,20,40} 20 4 24).trans (by decide +kernel)
theorem C52 : cash [(20,4,24),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C46 F48
theorem T7_758 : sieve roster 1 [(20,4,24),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,6,10,20,40} 20 20 13 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 13).trans (by decide +kernel)
theorem C53 : cash [(20,20,13),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F49
theorem T7_761 : sieve roster 1 [(20,20,13),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,6,10,20,40} 20 20 14 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 14).trans (by decide +kernel)
theorem C54 : cash [(20,20,14),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F50
theorem T7_762 : sieve roster 1 [(20,20,14),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,6,10,20,40} 20 20 15 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 15).trans (by decide +kernel)
theorem C55 : cash [(20,20,15),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F51
theorem T7_763 : sieve roster 1 [(20,20,15),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,6,10,20,40} 20 20 16 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 16).trans (by decide +kernel)
theorem C56 : cash [(20,20,16),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F52
theorem T7_764 : sieve roster 1 [(20,20,16),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,6,10,20,40} 20 20 17 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 17).trans (by decide +kernel)
theorem C57 : cash [(20,20,17),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F53
theorem T7_765 : sieve roster 1 [(20,20,17),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,4,6,10,20,40} 20 20 18 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 18).trans (by decide +kernel)
theorem C58 : cash [(20,20,18),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F54
theorem T7_766 : sieve roster 1 [(20,20,18),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,6,10,20,40} 20 20 19 ≤ 5 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 19).trans (by decide +kernel)
theorem C59 : cash [(20,20,19),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F55
theorem T7_767 : sieve roster 1 [(20,20,19),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F56 : fee56 {0,1,2,4,6,10,20,40} 20 20 21 ≤ 6 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 21).trans (by decide +kernel)
theorem C60 : cash [(20,20,21),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F56
theorem T7_768 : sieve roster 1 [(20,20,21),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F57 : fee56 {0,1,2,4,6,10,20,40} 20 20 22 ≤ 7 := (cost_forced {0,1,2,4,6,10,20,40} 20 20 22).trans (by decide +kernel)
theorem C61 : cash [(20,20,22),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C46 F57
theorem T7_769 : sieve roster 1 [(20,20,22),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,4,6,10,20,40} 40 2 42 ≤ 6 := (cost_cut {0,1,2,4,6,10,20,40} 40 2 42 4 (by decide +kernel)).trans (by decide +kernel)
theorem C62 : cash [(40,2,42),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,10,20,40}) (by decide +kernel) C48 F58
theorem T7_773 : sieve roster 1 [(40,2,42),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem F59 : fee56 {0,1,2,4,6,10,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,6,10,16,20} 20 16 36).trans (by decide +kernel)
theorem C63 : cash [(20,16,36),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F59
theorem F60 : fee56 {0,1,2,4,6,10,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,6,10,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C64 : cash [(36,20,56),(20,16,36),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,16,20,36}) (by decide +kernel) C63 F60
theorem L8_159 : sieve roster 0 [(36,20,56),(20,16,36),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C64 (by decide +kernel)
theorem F61 : fee56 {0,1,2,4,6,10,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,6,10,16,20} 20 20 40).trans (by decide +kernel)
theorem C65 : cash [(20,20,40),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,10,16,20}) (by decide +kernel) C11 F61
theorem F62 : fee56 {0,1,2,4,6,10,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,6,10,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C66 : cash [(40,16,56),(20,20,40),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,16,20,40}) (by decide +kernel) C65 F62
theorem L8_160 : sieve roster 0 [(40,16,56),(20,20,40),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C66 (by decide +kernel)
theorem L8_162 : sieve roster 0 [(36,20,56),(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_163 : sieve roster 0 [(40,16,56),(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F63 : fee56 {0,1,2,4,6,10,20,30} 20 10 26 ≤ 9 := (cost_basic {0,1,2,4,6,10,20,30} 20 10 26).trans (by decide +kernel)
theorem C67 : cash [(20,10,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,10,20,30}) (by decide +kernel) C28 F63
theorem F64 : fee56 {0,1,2,4,6,10,20,26,30} 30 26 56 ≤ 13 := (cost_basic {0,1,2,4,6,10,20,26,30} 30 26 56).trans (by decide +kernel)
theorem C68 : cash [(30,26,56),(20,10,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,10,20,26,30}) (by decide +kernel) C67 F64
theorem L8_164 : sieve roster 0 [(30,26,56),(20,10,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C68 (by decide +kernel)
theorem L8_166 : sieve roster 0 [(40,20,56),(40,20,60),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_693 : sieve roster 1 [(20,20,40),(10,4,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20,40}) (ds:=[0,1,2,4,6,10,14,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_696 : sieve roster 1 [(20,16,36),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,36}) (ds:=[0,1,2,4,6,10,16,20,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_159
theorem T7_697 : sieve roster 1 [(20,20,40),(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,40}) (ds:=[0,1,2,4,6,10,16,20,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_160
theorem T7_700 : sieve roster 1 [(20,20,40),(10,10,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,20,40}) (ds:=[0,1,2,4,6,10,12,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_703 : sieve roster 1 [(20,14,34),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20,34}) (ds:=[0,1,2,4,6,10,14,20,34]) (mx:=34) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_704 : sieve roster 1 [(20,20,40),(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20,40}) (ds:=[0,1,2,4,6,10,14,20,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_705 : sieve roster 1 [(16,16,32),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,32}) (ds:=[0,1,2,4,6,10,16,20,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_706 : sieve roster 1 [(20,10,30),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,30}) (ds:=[0,1,2,4,6,10,16,20,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_707 : sieve roster 1 [(20,16,36),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,36}) (ds:=[0,1,2,4,6,10,16,20,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_162
theorem T7_708 : sieve roster 1 [(20,20,40),(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,40}) (ds:=[0,1,2,4,6,10,16,20,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_163
theorem T7_714 : sieve roster 1 [(24,20,44),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,24,44}) (ds:=[0,1,2,4,6,10,20,24,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_715 : sieve roster 1 [(24,24,48),(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,24,48}) (ds:=[0,1,2,4,6,10,20,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_717 : sieve roster 1 [(20,20,40),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,40}) (ds:=[0,1,2,4,6,10,20,26,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_719 : sieve roster 1 [(26,10,36),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,36}) (ds:=[0,1,2,4,6,10,20,26,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_720 : sieve roster 1 [(26,20,46),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,46}) (ds:=[0,1,2,4,6,10,20,26,46]) (mx:=46) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_721 : sieve roster 1 [(26,26,52),(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,52}) (ds:=[0,1,2,4,6,10,20,26,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_740 : sieve roster 1 [(20,10,26),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,30}) (ds:=[0,1,2,4,6,10,20,26,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(30,26,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_164
theorem T7_744 : sieve roster 1 [(20,20,40),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,40}) (ds:=[0,1,2,4,6,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_746 : sieve roster 1 [(30,6,36),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,36}) (ds:=[0,1,2,4,6,10,20,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_747 : sieve roster 1 [(30,10,40),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,40}) (ds:=[0,1,2,4,6,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_748 : sieve roster 1 [(30,20,50),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,50}) (ds:=[0,1,2,4,6,10,20,30,50]) (mx:=50) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_749 : sieve roster 1 [(30,30,60),(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,60}) (ds:=[0,1,2,4,6,10,20,30,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_754 : sieve roster 1 [(10,10,16),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20,40}) (ds:=[0,1,2,4,6,10,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_759 : sieve roster 1 [(20,6,26),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,40}) (ds:=[0,1,2,4,6,10,20,26,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_760 : sieve roster 1 [(20,10,30),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,40}) (ds:=[0,1,2,4,6,10,20,30,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_770 : sieve roster 1 [(20,20,24),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,24,40}) (ds:=[0,1,2,4,6,10,20,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_771 : sieve roster 1 [(20,20,26),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26,40}) (ds:=[0,1,2,4,6,10,20,26,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_772 : sieve roster 1 [(20,20,30),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30,40}) (ds:=[0,1,2,4,6,10,20,30,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_774 : sieve roster 1 [(40,4,44),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40,44}) (ds:=[0,1,2,4,6,10,20,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_775 : sieve roster 1 [(40,6,46),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40,46}) (ds:=[0,1,2,4,6,10,20,40,46]) (mx:=46) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_776 : sieve roster 1 [(40,10,50),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40,50}) (ds:=[0,1,2,4,6,10,20,40,50]) (mx:=50) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_777 : sieve roster 1 [(40,20,60),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40,60}) (ds:=[0,1,2,4,6,10,20,40,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_166
theorem T7_778 : sieve roster 1 [(40,40,80),(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40,80}) (ds:=[0,1,2,4,6,10,20,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_219 : sieve roster 2 [(10,4,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20}) (ds:=[0,1,2,4,6,10,14,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_692
  · exact T7_693
theorem T6_220 : sieve roster 2 [(10,6,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20}) (ds:=[0,1,2,4,6,10,16,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,10,30),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_694
  · exact T7_695
  · exact T7_696
  · exact T7_697
theorem T6_222 : sieve roster 2 [(10,10,12),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,20}) (ds:=[0,1,2,4,6,10,12,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_699
  · exact T7_700
theorem T6_223 : sieve roster 2 [(10,10,14),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,14,20}) (ds:=[0,1,2,4,6,10,14,20]) (mx:=20) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(20,10,30),(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_701
  · exact T7_702
  · exact T7_703
  · exact T7_704
theorem T6_224 : sieve roster 2 [(10,10,16),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,16,20}) (ds:=[0,1,2,4,6,10,16,20]) (mx:=20) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,10,30),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_705
  · exact T7_706
  · exact T7_707
  · exact T7_708
theorem T6_227 : sieve roster 2 [(20,4,24),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,24}) (ds:=[0,1,2,4,6,10,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,10,34),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_712
  · exact T7_713
  · exact T7_714
  · exact T7_715
theorem T6_228 : sieve roster 2 [(20,6,26),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,26}) (ds:=[0,1,2,4,6,10,20,26]) (mx:=26) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,10,30),(20,20,40),(26,6,32),(26,10,36),(26,20,46),(26,26,52)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_716
  · exact T7_717
  · exact T7_718
  · exact T7_719
  · exact T7_720
  · exact T7_721
end GP67
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP67
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_229 : sieve roster 2 [(20,10,30),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,30}) (ds:=[0,1,2,4,6,10,20,30]) (mx:=30) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,10,14),(10,10,15),(10,10,16),(10,10,17),(10,10,18),(10,10,19),(20,6,26),(20,10,14),(20,10,15),(20,10,16),(20,10,17),(20,10,18),(20,10,19),(20,10,21),(20,10,22),(20,10,23),(20,10,24),(20,10,25),(20,10,26),(20,10,27),(20,10,28),(20,10,29),(20,20,40),(30,4,34),(30,6,36),(30,10,40),(30,20,50),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_722
  · exact T7_723
  · exact T7_724
  · exact T7_725
  · exact T7_726
  · exact T7_727
  · exact T7_728
  · exact T7_729
  · exact T7_730
  · exact T7_731
  · exact T7_732
  · exact T7_733
  · exact T7_734
  · exact T7_735
  · exact T7_736
  · exact T7_737
  · exact T7_738
  · exact T7_739
  · exact T7_740
  · exact T7_741
  · exact T7_742
  · exact T7_743
  · exact T7_744
  · exact T7_745
  · exact T7_746
  · exact T7_747
  · exact T7_748
  · exact T7_749
theorem T6_230 : sieve roster 2 [(20,20,40),(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20,40}) (ds:=[0,1,2,4,6,10,20,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,6,16),(10,10,13),(10,10,14),(10,10,15),(10,10,16),(10,10,17),(10,10,18),(10,10,19),(20,4,24),(20,6,26),(20,10,30),(20,20,13),(20,20,14),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,24),(20,20,26),(20,20,30),(40,2,42),(40,4,44),(40,6,46),(40,10,50),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_750
  · exact T7_751
  · exact T7_752
  · exact T7_753
  · exact T7_754
  · exact T7_755
  · exact T7_756
  · exact T7_757
  · exact T7_758
  · exact T7_759
  · exact T7_760
  · exact T7_761
  · exact T7_762
  · exact T7_763
  · exact T7_764
  · exact T7_765
  · exact T7_766
  · exact T7_767
  · exact T7_768
  · exact T7_769
  · exact T7_770
  · exact T7_771
  · exact T7_772
  · exact T7_773
  · exact T7_774
  · exact T7_775
  · exact T7_776
  · exact T7_777
  · exact T7_778
theorem T5_67 : sieve roster 3 [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,20}) (ds:=[0,1,2,4,6,10,20]) (mx:=20) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(10,2,12),(10,4,14),(10,6,16),(10,10,11),(10,10,12),(10,10,14),(10,10,16),(20,1,21),(20,2,22),(20,4,24),(20,6,26),(20,10,30),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_217
  · exact T6_218
  · exact T6_219
  · exact T6_220
  · exact T6_221
  · exact T6_222
  · exact T6_223
  · exact T6_224
  · exact T6_225
  · exact T6_226
  · exact T6_227
  · exact T6_228
  · exact T6_229
  · exact T6_230
theorem row5_67 : sieve roster 3 [(10,10,20),(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := T5_67
end GP67
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP78
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,6,12,18} 6 4 10 ≤ 4 := (cost_cut {0,1,2,4,6,12,18} 6 4 10 8 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,4,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F0
theorem T6_273 : sieve roster 2 [(6,4,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C1 _) _) (by decide +kernel))
theorem C2 : cash [(4,2,6),(2,2,4),(1,1,2)] ≤ 3 := (tab_basic _).trans (by decide +kernel)
theorem F1 : fee56 {0,1,2,4,6} 6 6 12 ≤ 5 := (cost_packed {0,1,2,4,6} 6 6 12 8 (by decide +kernel)).trans (by decide +kernel)
theorem C3 : cash [(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 8 := tab_cons (D:={0,1,2,4,6}) (by decide +kernel) C2 F1
theorem F2 : fee56 {0,1,2,4,6,12} 12 6 18 ≤ 7 := (cost_basic {0,1,2,4,6,12} 12 6 18).trans (by decide +kernel)
theorem C4 : cash [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,4,6,12}) (by decide +kernel) C3 F2
theorem F3 : fee56 {0,1,2,4,6,12,18} 6 6 10 ≤ 5 := (cost_basic {0,1,2,4,6,12,18} 6 6 10).trans (by decide +kernel)
theorem C5 : cash [(6,6,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F3
theorem T6_274 : sieve roster 2 [(6,6,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C5 _) _) (by decide +kernel))
theorem F4 : fee56 {0,1,2,4,6,12,18} 6 6 11 ≤ 5 := (cost_packed {0,1,2,4,6,12,18} 6 6 11 8 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(6,6,11),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F4
theorem T6_275 : sieve roster 2 [(6,6,11),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,6,12,18} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,6,12,18} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(12,2,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F5
theorem T6_276 : sieve roster 2 [(12,2,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,6,12,18} 12 6 10 ≤ 4 := (cost_forced {0,1,2,4,6,12,18} 12 6 10).trans (by decide +kernel)
theorem C8 : cash [(12,6,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F6
theorem T6_278 : sieve roster 2 [(12,6,10),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,6,12,18} 12 6 11 ≤ 4 := (cost_forced {0,1,2,4,6,12,18} 12 6 11).trans (by decide +kernel)
theorem C9 : cash [(12,6,11),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F7
theorem T6_279 : sieve roster 2 [(12,6,11),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,6,12,18} 12 6 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,18} 12 6 13).trans (by decide +kernel)
theorem C10 : cash [(12,6,13),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F8
theorem T6_280 : sieve roster 2 [(12,6,13),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem B0 : gpK [(12,6,15),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 6 15 [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_282 : sieve roster 2 [(12,6,15),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B0
theorem B1 : gpK [(12,6,17),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 6 17 [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T6_284 : sieve roster 2 [(12,6,17),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 2 B1
theorem F9 : fee56 {0,1,2,4,6,12,18} 18 1 19 ≤ 4 := (cost_cut {0,1,2,4,6,12,18} 18 1 19 2 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(18,1,19),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F9
theorem T6_286 : sieve roster 2 [(18,1,19),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,6,12,18} 18 2 20 ≤ 5 := (cost_cut {0,1,2,4,6,12,18} 18 2 20 4 (by decide +kernel)).trans (by decide +kernel)
theorem C12 : cash [(18,2,20),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F10
theorem T6_287 : sieve roster 2 [(18,2,20),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,4,6,12,18} 12 4 16 ≤ 6 := (cost_basic {0,1,2,4,6,12,18} 12 4 16).trans (by decide +kernel)
theorem C13 : cash [(12,4,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F11
theorem F12 : fee56 {0,1,2,4,6,12,16,18} 18 16 34 ≤ 11 := (cost_basic {0,1,2,4,6,12,16,18} 18 16 34).trans (by decide +kernel)
theorem C14 : cash [(18,16,34),(12,4,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,18}) (by decide +kernel) C13 F12
theorem T7_907 : sieve roster 1 [(18,16,34),(12,4,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,4,6,12,18} 12 6 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,18} 12 6 14).trans (by decide +kernel)
theorem C15 : cash [(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C0 F13
theorem F14 : fee56 {0,1,2,4,6,12,14,18} 14 14 28 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,18} 14 14 28).trans (by decide +kernel)
theorem C16 : cash [(14,14,28),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,18}) (by decide +kernel) C15 F14
theorem T7_915 : sieve roster 1 [(14,14,28),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C16 _) _) (by decide +kernel))
theorem F15 : fee56 {0,1,2,4,6,12,14,18} 18 12 30 ≤ 10 := (cost_basic {0,1,2,4,6,12,14,18} 18 12 30).trans (by decide +kernel)
theorem C17 : cash [(18,12,30),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,18}) (by decide +kernel) C15 F15
theorem T7_916 : sieve roster 1 [(18,12,30),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem C18 : cash [(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F13
theorem F16 : fee56 {0,1,2,4,6,12,14,18} 18 14 32 ≤ 11 := (cost_basic {0,1,2,4,6,12,14,18} 18 14 32).trans (by decide +kernel)
theorem C19 : cash [(18,14,32),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,14,18}) (by decide +kernel) C18 F16
theorem T7_917 : sieve roster 1 [(18,14,32),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,4,6,12,18} 12 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,12,18} 12 6 16).trans (by decide +kernel)
theorem C20 : cash [(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F17
theorem F18 : fee56 {0,1,2,4,6,12,16,18} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,18} 16 16 32).trans (by decide +kernel)
theorem C21 : cash [(16,16,32),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,18}) (by decide +kernel) C20 F18
theorem T7_923 : sieve roster 1 [(16,16,32),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,6,12,16,18} 18 12 30 ≤ 10 := (cost_basic {0,1,2,4,6,12,16,18} 18 12 30).trans (by decide +kernel)
theorem C22 : cash [(18,12,30),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,16,18}) (by decide +kernel) C20 F19
theorem T7_924 : sieve roster 1 [(18,12,30),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C22 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,6,12,18} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,18} 12 12 24).trans (by decide +kernel)
theorem C23 : cash [(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F20
theorem F21 : fee56 {0,1,2,4,6,12,18,24} 18 12 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,18,24} 18 12 30).trans (by decide +kernel)
theorem C24 : cash [(18,12,30),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C23 F21
theorem T7_931 : sieve roster 1 [(18,12,30),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C24 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,6,12,18,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,18,24} 24 6 30).trans (by decide +kernel)
theorem C25 : cash [(24,6,30),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C23 F22
theorem T7_933 : sieve roster 1 [(24,6,30),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,6,12,18} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,6,12,18} 18 4 22).trans (by decide +kernel)
theorem C26 : cash [(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F23
theorem F24 : fee56 {0,1,2,4,6,12,18,22} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,18,22} 18 18 36).trans (by decide +kernel)
theorem C27 : cash [(18,18,36),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,22}) (by decide +kernel) C26 F24
theorem T7_940 : sieve roster 1 [(18,18,36),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C27 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,6,12,18,22} 22 12 34 ≤ 10 := (cost_basic {0,1,2,4,6,12,18,22} 22 12 34).trans (by decide +kernel)
theorem C28 : cash [(22,12,34),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,22}) (by decide +kernel) C26 F25
theorem T7_941 : sieve roster 1 [(22,12,34),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,6,12,18} 18 6 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,18} 18 6 24).trans (by decide +kernel)
theorem C29 : cash [(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F26
theorem C30 : cash [(18,12,30),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C29 F21
theorem T7_944 : sieve roster 1 [(18,12,30),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C30 _) _) (by decide +kernel))
theorem C31 : cash [(24,6,30),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,24}) (by decide +kernel) C29 F22
theorem T7_946 : sieve roster 1 [(24,6,30),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,6,12,18} 18 12 30 ≤ 9 := (cost_basic {0,1,2,4,6,12,18} 18 12 30).trans (by decide +kernel)
theorem C32 : cash [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F27
theorem F28 : fee56 {0,1,2,4,6,12,18,30} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,18,30} 12 12 24).trans (by decide +kernel)
theorem C33 : cash [(12,12,24),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C32 F28
theorem T7_950 : sieve roster 1 [(12,12,24),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C33 _) _) (by decide +kernel))
theorem F29 : fee56 {0,1,2,4,6,12,18,30} 18 6 24 ≤ 8 := (cost_basic {0,1,2,4,6,12,18,30} 18 6 24).trans (by decide +kernel)
theorem C34 : cash [(18,6,24),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C32 F29
theorem T7_951 : sieve roster 1 [(18,6,24),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem C35 : cash [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F30 : fee56 {0,1,2,4,6,12,18,30} 18 12 14 ≤ 4 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 14).trans (by decide +kernel)
theorem C36 : cash [(18,12,14),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F30
theorem T7_952 : sieve roster 1 [(18,12,14),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F31 : fee56 {0,1,2,4,6,12,18,30} 18 12 15 ≤ 4 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 15).trans (by decide +kernel)
theorem C37 : cash [(18,12,15),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F31
theorem T7_953 : sieve roster 1 [(18,12,15),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,6,12,18,30} 18 12 16 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 16).trans (by decide +kernel)
theorem C38 : cash [(18,12,16),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F32
theorem T7_954 : sieve roster 1 [(18,12,16),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,6,12,18,30} 18 12 17 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 17).trans (by decide +kernel)
theorem C39 : cash [(18,12,17),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F33
theorem T7_955 : sieve roster 1 [(18,12,17),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,6,12,18,30} 18 12 19 ≤ 6 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 19).trans (by decide +kernel)
theorem C40 : cash [(18,12,19),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F34
theorem T7_956 : sieve roster 1 [(18,12,19),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,6,12,18,30} 18 12 20 ≤ 7 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 20).trans (by decide +kernel)
theorem C41 : cash [(18,12,20),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F35
theorem T7_957 : sieve roster 1 [(18,12,20),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,6,12,18,30} 18 12 21 ≤ 7 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 21).trans (by decide +kernel)
theorem C42 : cash [(18,12,21),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C35 F36
theorem T7_958 : sieve roster 1 [(18,12,21),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,6,12,18,30} 18 12 22 ≤ 8 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 22).trans (by decide +kernel)
theorem C43 : cash [(18,12,22),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C32 F37
theorem T7_959 : sieve roster 1 [(18,12,22),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,6,12,18,30} 18 12 23 ≤ 8 := (cost_forced {0,1,2,4,6,12,18,30} 18 12 23).trans (by decide +kernel)
theorem C44 : cash [(18,12,23),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C32 F38
theorem T7_960 : sieve roster 1 [(18,12,23),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem B2 : gpK [(18,12,25),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 18 12 25 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_962 : sieve roster 1 [(18,12,25),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem B3 : gpK [(18,12,26),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 18 12 26 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_963 : sieve roster 1 [(18,12,26),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(18,12,27),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 18 12 27 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_964 : sieve roster 1 [(18,12,27),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem B5 : gpK [(18,12,28),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 18 12 28 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_965 : sieve roster 1 [(18,12,28),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem B6 : gpK [(18,12,29),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 18 12 29 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_966 : sieve roster 1 [(18,12,29),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem F39 : fee56 {0,1,2,4,6,12,18,30} 30 4 34 ≤ 8 := (cost_basic {0,1,2,4,6,12,18,30} 30 4 34).trans (by decide +kernel)
theorem C45 : cash [(30,4,34),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,30}) (by decide +kernel) C32 F39
theorem T7_968 : sieve roster 1 [(30,4,34),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem C46 : cash [(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F40 : fee56 {0,1,2,4,6,12,18,36} 12 6 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 12 6 13).trans (by decide +kernel)
theorem C47 : cash [(12,6,13),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F40
theorem T7_973 : sieve roster 1 [(12,6,13),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,6,12,18,36} 12 6 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,18,36} 12 6 14).trans (by decide +kernel)
theorem C48 : cash [(12,6,14),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F41
theorem T7_974 : sieve roster 1 [(12,6,14),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,4,6,12,18,36} 12 6 15 ≤ 6 := (cost_forced {0,1,2,4,6,12,18,36} 12 6 15).trans (by decide +kernel)
theorem C49 : cash [(12,6,15),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F42
theorem T7_975 : sieve roster 1 [(12,6,15),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,6,12,18} 18 18 36 ≤ 10 := (cost_basic {0,1,2,4,6,12,18} 18 18 36).trans (by decide +kernel)
theorem C50 : cash [(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,6,12,18}) (by decide +kernel) C4 F43
theorem F44 : fee56 {0,1,2,4,6,12,18,36} 12 6 16 ≤ 7 := (cost_basic {0,1,2,4,6,12,18,36} 12 6 16).trans (by decide +kernel)
theorem C51 : cash [(12,6,16),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C50 F44
theorem T7_976 : sieve roster 1 [(12,6,16),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,6,12,18,36} 12 6 17 ≤ 7 := (cost_basic {0,1,2,4,6,12,18,36} 12 6 17).trans (by decide +kernel)
theorem C52 : cash [(12,6,17),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C50 F45
theorem T7_977 : sieve roster 1 [(12,6,17),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,6,12,18,36} 18 4 22 ≤ 7 := (cost_basic {0,1,2,4,6,12,18,36} 18 4 22).trans (by decide +kernel)
theorem C53 : cash [(18,4,22),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C50 F46
theorem T7_979 : sieve roster 1 [(18,4,22),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,6,12,18,36} 18 18 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 13).trans (by decide +kernel)
theorem C54 : cash [(18,18,13),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F47
theorem T7_982 : sieve roster 1 [(18,18,13),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,6,12,18,36} 18 18 14 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 14).trans (by decide +kernel)
theorem C55 : cash [(18,18,14),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F48
theorem T7_983 : sieve roster 1 [(18,18,14),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,6,12,18,36} 18 18 15 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 15).trans (by decide +kernel)
theorem C56 : cash [(18,18,15),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F49
theorem T7_984 : sieve roster 1 [(18,18,15),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,6,12,18,36} 18 18 16 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 16).trans (by decide +kernel)
theorem C57 : cash [(18,18,16),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F50
theorem T7_985 : sieve roster 1 [(18,18,16),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,6,12,18,36} 18 18 17 ≤ 5 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 17).trans (by decide +kernel)
theorem C58 : cash [(18,18,17),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F51
theorem T7_986 : sieve roster 1 [(18,18,17),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,4,6,12,18,36} 18 18 19 ≤ 6 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 19).trans (by decide +kernel)
theorem C59 : cash [(18,18,19),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F52
theorem T7_987 : sieve roster 1 [(18,18,19),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,4,6,12,18,36} 18 18 20 ≤ 7 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 20).trans (by decide +kernel)
theorem C60 : cash [(18,18,20),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C50 F53
theorem T7_988 : sieve roster 1 [(18,18,20),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,4,6,12,18,36} 18 18 21 ≤ 7 := (cost_forced {0,1,2,4,6,12,18,36} 18 18 21).trans (by decide +kernel)
theorem C61 : cash [(18,18,21),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C50 F54
theorem T7_989 : sieve roster 1 [(18,18,21),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,4,6,12,18,36} 36 2 38 ≤ 6 := (cost_cut {0,1,2,4,6,12,18,36} 36 2 38 4 (by decide +kernel)).trans (by decide +kernel)
theorem C62 : cash [(36,2,38),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,18,36}) (by decide +kernel) C46 F55
theorem T7_994 : sieve roster 1 [(36,2,38),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem T7_908 : sieve roster 1 [(18,18,36),(12,4,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18,36}) (ds:=[0,1,2,4,6,12,16,18,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_918 : sieve roster 1 [(18,18,36),(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,18,36}) (ds:=[0,1,2,4,6,12,14,18,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_925 : sieve roster 1 [(18,16,34),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18,34}) (ds:=[0,1,2,4,6,12,16,18,34]) (mx:=34) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_926 : sieve roster 1 [(18,18,36),(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18,36}) (ds:=[0,1,2,4,6,12,16,18,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_932 : sieve roster 1 [(18,18,36),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_934 : sieve roster 1 [(24,12,36),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_935 : sieve roster 1 [(24,18,42),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_936 : sieve roster 1 [(24,24,48),(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_942 : sieve roster 1 [(22,18,40),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,22,40}) (ds:=[0,1,2,4,6,12,18,22,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_943 : sieve roster 1 [(22,22,44),(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,22,44}) (ds:=[0,1,2,4,6,12,18,22,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_945 : sieve roster 1 [(18,18,36),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_947 : sieve roster 1 [(24,12,36),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_948 : sieve roster 1 [(24,18,42),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_949 : sieve roster 1 [(24,24,48),(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_961 : sieve roster 1 [(18,12,24),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,30}) (ds:=[0,1,2,4,6,12,18,24,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_967 : sieve roster 1 [(18,18,36),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,36}) (ds:=[0,1,2,4,6,12,18,30,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_969 : sieve roster 1 [(30,6,36),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,36}) (ds:=[0,1,2,4,6,12,18,30,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_970 : sieve roster 1 [(30,12,42),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,42}) (ds:=[0,1,2,4,6,12,18,30,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_971 : sieve roster 1 [(30,18,48),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,48}) (ds:=[0,1,2,4,6,12,18,30,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_972 : sieve roster 1 [(30,30,60),(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,60}) (ds:=[0,1,2,4,6,12,18,30,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_978 : sieve roster 1 [(12,12,24),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_980 : sieve roster 1 [(18,6,24),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_981 : sieve roster 1 [(18,12,30),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,36}) (ds:=[0,1,2,4,6,12,18,30,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_990 : sieve roster 1 [(18,18,22),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,22,36}) (ds:=[0,1,2,4,6,12,18,22,36]) (mx:=36) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_991 : sieve roster 1 [(18,18,23),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,23,36}) (ds:=[0,1,2,4,6,12,18,23,36]) (mx:=36) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_992 : sieve roster 1 [(18,18,24),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_993 : sieve roster 1 [(18,18,30),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30,36}) (ds:=[0,1,2,4,6,12,18,30,36]) (mx:=36) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_995 : sieve roster 1 [(36,4,40),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36,40}) (ds:=[0,1,2,4,6,12,18,36,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_996 : sieve roster 1 [(36,6,42),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36,42}) (ds:=[0,1,2,4,6,12,18,36,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_997 : sieve roster 1 [(36,12,48),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36,48}) (ds:=[0,1,2,4,6,12,18,36,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_998 : sieve roster 1 [(36,18,54),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36,54}) (ds:=[0,1,2,4,6,12,18,36,54]) (mx:=54) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_999 : sieve roster 1 [(36,36,72),(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36,72}) (ds:=[0,1,2,4,6,12,18,36,72]) (mx:=72) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_277 : sieve roster 2 [(12,4,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18}) (ds:=[0,1,2,4,6,12,16,18]) (mx:=18) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_907
  · exact T7_908
theorem T6_281 : sieve roster 2 [(12,6,14),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,18}) (ds:=[0,1,2,4,6,12,14,18]) (mx:=18) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(18,12,30),(18,14,32),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_915
  · exact T7_916
  · exact T7_917
  · exact T7_918
theorem T6_283 : sieve roster 2 [(12,6,16),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,18}) (ds:=[0,1,2,4,6,12,16,18]) (mx:=18) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(18,12,30),(18,16,34),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_923
  · exact T7_924
  · exact T7_925
  · exact T7_926
theorem T6_285 : sieve roster 2 [(12,12,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_931
  · exact T7_932
  · exact T7_933
  · exact T7_934
  · exact T7_935
  · exact T7_936
theorem T6_288 : sieve roster 2 [(18,4,22),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,22}) (ds:=[0,1,2,4,6,12,18,22]) (mx:=22) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,18,36),(22,12,34),(22,18,40),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_940
  · exact T7_941
  · exact T7_942
  · exact T7_943
theorem T6_289 : sieve roster 2 [(18,6,24),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24}) (ds:=[0,1,2,4,6,12,18,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(18,12,30),(18,18,36),(24,6,30),(24,12,36),(24,18,42),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_944
  · exact T7_945
  · exact T7_946
  · exact T7_947
  · exact T7_948
  · exact T7_949
theorem T6_290 : sieve roster 2 [(18,12,30),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,30}) (ds:=[0,1,2,4,6,12,18,30]) (mx:=30) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(18,6,24),(18,12,14),(18,12,15),(18,12,16),(18,12,17),(18,12,19),(18,12,20),(18,12,21),(18,12,22),(18,12,23),(18,12,24),(18,12,25),(18,12,26),(18,12,27),(18,12,28),(18,12,29),(18,18,36),(30,4,34),(30,6,36),(30,12,42),(30,18,48),(30,30,60)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_950
  · exact T7_951
  · exact T7_952
  · exact T7_953
  · exact T7_954
  · exact T7_955
  · exact T7_956
  · exact T7_957
  · exact T7_958
  · exact T7_959
  · exact T7_960
  · exact T7_961
  · exact T7_962
  · exact T7_963
  · exact T7_964
  · exact T7_965
  · exact T7_966
  · exact T7_967
  · exact T7_968
  · exact T7_969
  · exact T7_970
  · exact T7_971
  · exact T7_972
theorem T6_291 : sieve roster 2 [(18,18,36),(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,36}) (ds:=[0,1,2,4,6,12,18,36]) (mx:=36) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,6,13),(12,6,14),(12,6,15),(12,6,16),(12,6,17),(12,12,24),(18,4,22),(18,6,24),(18,12,30),(18,18,13),(18,18,14),(18,18,15),(18,18,16),(18,18,17),(18,18,19),(18,18,20),(18,18,21),(18,18,22),(18,18,23),(18,18,24),(18,18,30),(36,2,38),(36,4,40),(36,6,42),(36,12,48),(36,18,54),(36,36,72)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_973
  · exact T7_974
  · exact T7_975
  · exact T7_976
  · exact T7_977
  · exact T7_978
  · exact T7_979
  · exact T7_980
  · exact T7_981
  · exact T7_982
  · exact T7_983
  · exact T7_984
  · exact T7_985
  · exact T7_986
  · exact T7_987
  · exact T7_988
  · exact T7_989
  · exact T7_990
  · exact T7_991
  · exact T7_992
  · exact T7_993
  · exact T7_994
  · exact T7_995
  · exact T7_996
  · exact T7_997
  · exact T7_998
  · exact T7_999
theorem T5_78 : sieve roster 3 [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18}) (ds:=[0,1,2,4,6,12,18]) (mx:=18) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,4,10),(6,6,10),(6,6,11),(12,2,14),(12,4,16),(12,6,10),(12,6,11),(12,6,13),(12,6,14),(12,6,15),(12,6,16),(12,6,17),(12,12,24),(18,1,19),(18,2,20),(18,4,22),(18,6,24),(18,12,30),(18,18,36)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_273
  · exact T6_274
  · exact T6_275
  · exact T6_276
  · exact T6_277
  · exact T6_278
  · exact T6_279
  · exact T6_280
  · exact T6_281
  · exact T6_282
  · exact T6_283
  · exact T6_284
  · exact T6_285
  · exact T6_286
  · exact T6_287
  · exact T6_288
  · exact T6_289
  · exact T6_290
  · exact T6_291
theorem row5_78 : sieve roster 3 [(12,6,18),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := T5_78
end GP78
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP27
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(3,3,6),(2,1,3),(1,1,2)] ≤ 2 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,3,6} 6 6 12 ≤ 5 := (cost_cut {0,1,2,3,6} 6 6 12 9 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 7 := tab_cons (D:={0,1,2,3,6}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,3,6,12} 12 12 24 ≤ 8 := (cost_basic {0,1,2,3,6,12} 12 12 24).trans (by decide +kernel)
theorem C2 : cash [(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,3,6,12}) (by decide +kernel) C1 F1
theorem F2 : fee56 {0,1,2,3,6,12,24} 6 6 10 ≤ 5 := (cost_basic {0,1,2,3,6,12,24} 6 6 10).trans (by decide +kernel)
theorem C3 : cash [(6,6,10),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F2
theorem T6_77 : sieve roster 2 [(6,6,10),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,3,6,12,24} 6 6 11 ≤ 5 := (cost_cut {0,1,2,3,6,12,24} 6 6 11 9 (by decide +kernel)).trans (by decide +kernel)
theorem C4 : cash [(6,6,11),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F3
theorem T6_78 : sieve roster 2 [(6,6,11),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,3,6,12,24} 12 2 14 ≤ 4 := (cost_cut {0,1,2,3,6,12,24} 12 2 14 3 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(12,2,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F4
theorem T6_79 : sieve roster 2 [(12,2,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,3,6,12,24} 12 3 15 ≤ 5 := (cost_cut {0,1,2,3,6,12,24} 12 3 15 6 (by decide +kernel)).trans (by decide +kernel)
theorem C7 : cash [(12,3,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F5
theorem T6_80 : sieve roster 2 [(12,3,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,3,6,12,24} 12 12 10 ≤ 4 := (cost_forced {0,1,2,3,6,12,24} 12 12 10).trans (by decide +kernel)
theorem C8 : cash [(12,12,10),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F6
theorem T6_82 : sieve roster 2 [(12,12,10),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,3,6,12,24} 12 12 11 ≤ 4 := (cost_forced {0,1,2,3,6,12,24} 12 12 11).trans (by decide +kernel)
theorem C9 : cash [(12,12,11),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F7
theorem T6_83 : sieve roster 2 [(12,12,11),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,3,6,12,24} 12 12 13 ≤ 5 := (cost_forced {0,1,2,3,6,12,24} 12 12 13).trans (by decide +kernel)
theorem C10 : cash [(12,12,13),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F8
theorem T6_84 : sieve roster 2 [(12,12,13),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,3,6,12,24} 24 1 25 ≤ 4 := (cost_cut {0,1,2,3,6,12,24} 24 1 25 2 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(24,1,25),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F9
theorem T6_88 : sieve roster 2 [(24,1,25),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,3,6,12,24} 24 2 26 ≤ 5 := (cost_cut {0,1,2,3,6,12,24} 24 2 26 3 (by decide +kernel)).trans (by decide +kernel)
theorem C12 : cash [(24,2,26),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F10
theorem T6_89 : sieve roster 2 [(24,2,26),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C12 _) _) (by decide +kernel))
theorem F11 : fee56 {0,1,2,3,6,12,24} 12 6 18 ≤ 7 := (cost_basic {0,1,2,3,6,12,24} 12 6 18).trans (by decide +kernel)
theorem C13 : cash [(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F11
theorem F12 : fee56 {0,1,2,3,6,12,18,24} 18 18 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,18,24} 18 18 36).trans (by decide +kernel)
theorem C14 : cash [(18,18,36),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C13 F12
theorem T7_230 : sieve roster 1 [(18,18,36),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C14 _) _) (by decide +kernel))
theorem F13 : fee56 {0,1,2,3,6,12,18,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,18,24} 24 12 36).trans (by decide +kernel)
theorem C15 : cash [(24,12,36),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C13 F13
theorem T7_231 : sieve roster 1 [(24,12,36),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,3,6,12,24} 12 12 14 ≤ 6 := (cost_forced {0,1,2,3,6,12,24} 12 12 14).trans (by decide +kernel)
theorem C16 : cash [(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F14
theorem F15 : fee56 {0,1,2,3,6,12,14,24} 14 14 28 ≤ 10 := (cost_basic {0,1,2,3,6,12,14,24} 14 14 28).trans (by decide +kernel)
theorem C17 : cash [(14,14,28),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,24}) (by decide +kernel) C16 F15
theorem T7_240 : sieve roster 1 [(14,14,28),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,3,6,12,14,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,3,6,12,14,24} 24 6 30).trans (by decide +kernel)
theorem C18 : cash [(24,6,30),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,14,24}) (by decide +kernel) C16 F16
theorem T7_241 : sieve roster 1 [(24,6,30),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C18 _) _) (by decide +kernel))
theorem F17 : fee56 {0,1,2,3,6,12,14,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,14,24} 24 12 36).trans (by decide +kernel)
theorem C19 : cash [(24,12,36),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,24}) (by decide +kernel) C16 F17
theorem T7_242 : sieve roster 1 [(24,12,36),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem C20 : cash [(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F14
theorem F18 : fee56 {0,1,2,3,6,12,14,24} 24 14 38 ≤ 11 := (cost_basic {0,1,2,3,6,12,14,24} 24 14 38).trans (by decide +kernel)
theorem C21 : cash [(24,14,38),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,14,24}) (by decide +kernel) C20 F18
theorem T7_243 : sieve roster 1 [(24,14,38),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,3,6,12,24} 12 12 15 ≤ 7 := (cost_forced {0,1,2,3,6,12,24} 12 12 15).trans (by decide +kernel)
theorem C22 : cash [(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F19
theorem F20 : fee56 {0,1,2,3,6,12,15,24} 15 15 30 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,24} 15 15 30).trans (by decide +kernel)
theorem C23 : cash [(15,15,30),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,24}) (by decide +kernel) C22 F20
theorem T7_245 : sieve roster 1 [(15,15,30),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem C24 : cash [(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F19
theorem F21 : fee56 {0,1,2,3,6,12,15,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,3,6,12,15,24} 24 6 30).trans (by decide +kernel)
theorem C25 : cash [(24,6,30),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,24}) (by decide +kernel) C24 F21
theorem T7_246 : sieve roster 1 [(24,6,30),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,3,6,12,15,24} 24 12 36 ≤ 10 := (cost_basic {0,1,2,3,6,12,15,24} 24 12 36).trans (by decide +kernel)
theorem C26 : cash [(24,12,36),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,15,24}) (by decide +kernel) C22 F22
theorem T7_247 : sieve roster 1 [(24,12,36),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,3,6,12,24} 12 12 18 ≤ 8 := (cost_basic {0,1,2,3,6,12,24} 12 12 18).trans (by decide +kernel)
theorem C27 : cash [(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F23
theorem F24 : fee56 {0,1,2,3,6,12,18,24} 18 12 30 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,24} 18 12 30).trans (by decide +kernel)
theorem C28 : cash [(18,12,30),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C27 F24
theorem T7_250 : sieve roster 1 [(18,12,30),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,3,6,12,18,24} 24 6 30 ≤ 9 := (cost_basic {0,1,2,3,6,12,18,24} 24 6 30).trans (by decide +kernel)
theorem C29 : cash [(24,6,30),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,18,24}) (by decide +kernel) C27 F25
theorem T7_252 : sieve roster 1 [(24,6,30),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,3,6,12,24} 24 3 27 ≤ 6 := (cost_cut {0,1,2,3,6,12,24} 24 3 27 6 (by decide +kernel)).trans (by decide +kernel)
theorem C30 : cash [(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C5 F26
theorem F27 : fee56 {0,1,2,3,6,12,24,27} 24 24 48 ≤ 10 := (cost_basic {0,1,2,3,6,12,24,27} 24 24 48).trans (by decide +kernel)
theorem C31 : cash [(24,24,48),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,27}) (by decide +kernel) C30 F27
theorem T7_259 : sieve roster 1 [(24,24,48),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,3,6,12,24,27} 27 12 39 ≤ 10 := (cost_basic {0,1,2,3,6,12,24,27} 27 12 39).trans (by decide +kernel)
theorem C32 : cash [(27,12,39),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,27}) (by decide +kernel) C30 F28
theorem T7_260 : sieve roster 1 [(27,12,39),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem C33 : cash [(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F26
theorem F29 : fee56 {0,1,2,3,6,12,24,27} 27 24 51 ≤ 11 := (cost_basic {0,1,2,3,6,12,24,27} 27 24 51).trans (by decide +kernel)
theorem C34 : cash [(27,24,51),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,27}) (by decide +kernel) C33 F29
theorem T7_261 : sieve roster 1 [(27,24,51),(24,3,27),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,3,6,12,24} 24 6 30 ≤ 8 := (cost_basic {0,1,2,3,6,12,24} 24 6 30).trans (by decide +kernel)
theorem C35 : cash [(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F30
theorem F31 : fee56 {0,1,2,3,6,12,24,30} 24 12 36 ≤ 9 := (cost_basic {0,1,2,3,6,12,24,30} 24 12 36).trans (by decide +kernel)
theorem C36 : cash [(24,12,36),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,30}) (by decide +kernel) C35 F31
theorem T7_263 : sieve roster 1 [(24,12,36),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C36 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,3,6,12,24,30} 30 6 36 ≤ 9 := (cost_basic {0,1,2,3,6,12,24,30} 30 6 36).trans (by decide +kernel)
theorem C37 : cash [(30,6,36),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,30}) (by decide +kernel) C35 F32
theorem T7_265 : sieve roster 1 [(30,6,36),(24,6,30),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem C38 : cash [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F33 : fee56 {0,1,2,3,6,12,24,36} 12 12 14 ≤ 6 := (cost_forced {0,1,2,3,6,12,24,36} 12 12 14).trans (by decide +kernel)
theorem C39 : cash [(12,12,14),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F33
theorem T7_269 : sieve roster 1 [(12,12,14),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C39 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,3,6,12,24,36} 12 12 15 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,36} 12 12 15).trans (by decide +kernel)
theorem C40 : cash [(12,12,15),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F34
theorem T7_270 : sieve roster 1 [(12,12,15),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,3,6,12,24,36} 12 12 16 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,36} 12 12 16).trans (by decide +kernel)
theorem C41 : cash [(12,12,16),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F35
theorem T7_271 : sieve roster 1 [(12,12,16),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,3,6,12,24,36} 12 12 17 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,36} 12 12 17).trans (by decide +kernel)
theorem C42 : cash [(12,12,17),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F36
theorem T7_272 : sieve roster 1 [(12,12,17),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,3,6,12,24} 24 12 36 ≤ 9 := (cost_basic {0,1,2,3,6,12,24} 24 12 36).trans (by decide +kernel)
theorem C43 : cash [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F37
theorem F38 : fee56 {0,1,2,3,6,12,24,36} 12 12 18 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 18).trans (by decide +kernel)
theorem C44 : cash [(12,12,18),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F38
theorem T7_273 : sieve roster 1 [(12,12,18),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,3,6,12,24,36} 12 12 19 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 19).trans (by decide +kernel)
theorem C45 : cash [(12,12,19),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F39
theorem T7_274 : sieve roster 1 [(12,12,19),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F40 : fee56 {0,1,2,3,6,12,24,36} 12 12 20 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 20).trans (by decide +kernel)
theorem C46 : cash [(12,12,20),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F40
theorem T7_275 : sieve roster 1 [(12,12,20),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,3,6,12,24,36} 12 12 21 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 21).trans (by decide +kernel)
theorem C47 : cash [(12,12,21),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F41
theorem T7_276 : sieve roster 1 [(12,12,21),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F42 : fee56 {0,1,2,3,6,12,24,36} 12 12 22 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 22).trans (by decide +kernel)
theorem C48 : cash [(12,12,22),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F42
theorem T7_277 : sieve roster 1 [(12,12,22),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,3,6,12,24,36} 12 12 23 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 12 12 23).trans (by decide +kernel)
theorem C49 : cash [(12,12,23),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F43
theorem T7_278 : sieve roster 1 [(12,12,23),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F44 : fee56 {0,1,2,3,6,12,24,36} 24 6 30 ≤ 8 := (cost_basic {0,1,2,3,6,12,24,36} 24 6 30).trans (by decide +kernel)
theorem C50 : cash [(24,6,30),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F44
theorem T7_279 : sieve roster 1 [(24,6,30),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C50 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,3,6,12,24,36} 24 12 14 ≤ 3 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 14).trans (by decide +kernel)
theorem C51 : cash [(24,12,14),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 28 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F45
theorem T7_280 : sieve roster 1 [(24,12,14),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,3,6,12,24,36} 24 12 15 ≤ 4 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 15).trans (by decide +kernel)
theorem C52 : cash [(24,12,15),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F46
theorem T7_281 : sieve roster 1 [(24,12,15),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,3,6,12,24,36} 24 12 16 ≤ 4 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 16).trans (by decide +kernel)
theorem C53 : cash [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F47
theorem T7_282 : sieve roster 1 [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C53 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,3,6,12,24,36} 24 12 17 ≤ 4 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 17).trans (by decide +kernel)
theorem C54 : cash [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 29 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F48
theorem T7_283 : sieve roster 1 [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,3,6,12,24,36} 24 12 18 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 18).trans (by decide +kernel)
theorem C55 : cash [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F49
theorem T7_284 : sieve roster 1 [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,3,6,12,24,36} 24 12 19 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 19).trans (by decide +kernel)
theorem C56 : cash [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F50
theorem T7_285 : sieve roster 1 [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,3,6,12,24,36} 24 12 20 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 20).trans (by decide +kernel)
theorem C57 : cash [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F51
theorem T7_286 : sieve roster 1 [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F52 : fee56 {0,1,2,3,6,12,24,36} 24 12 21 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 21).trans (by decide +kernel)
theorem C58 : cash [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F52
theorem T7_287 : sieve roster 1 [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F53 : fee56 {0,1,2,3,6,12,24,36} 24 12 22 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 22).trans (by decide +kernel)
theorem C59 : cash [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F53
theorem T7_288 : sieve roster 1 [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F54 : fee56 {0,1,2,3,6,12,24,36} 24 12 23 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 23).trans (by decide +kernel)
theorem C60 : cash [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F54
theorem T7_289 : sieve roster 1 [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F55 : fee56 {0,1,2,3,6,12,24,36} 24 12 25 ≤ 6 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 25).trans (by decide +kernel)
theorem C61 : cash [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F55
theorem T7_290 : sieve roster 1 [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C61 _) _) (by decide +kernel))
theorem F56 : fee56 {0,1,2,3,6,12,24,36} 24 12 26 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 26).trans (by decide +kernel)
theorem C62 : cash [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F56
theorem T7_291 : sieve roster 1 [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C62 _) _) (by decide +kernel))
theorem F57 : fee56 {0,1,2,3,6,12,24,36} 24 12 27 ≤ 8 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 27).trans (by decide +kernel)
theorem C63 : cash [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F57
theorem T7_292 : sieve roster 1 [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C63 _) _) (by decide +kernel))
theorem F58 : fee56 {0,1,2,3,6,12,24,36} 24 12 28 ≤ 8 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 28).trans (by decide +kernel)
theorem C64 : cash [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F58
theorem T7_293 : sieve roster 1 [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C64 _) _) (by decide +kernel))
theorem F59 : fee56 {0,1,2,3,6,12,24,36} 24 12 29 ≤ 8 := (cost_forced {0,1,2,3,6,12,24,36} 24 12 29).trans (by decide +kernel)
theorem C65 : cash [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C43 F59
theorem T7_294 : sieve roster 1 [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C65 _) _) (by decide +kernel))
theorem B0 : gpK [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 24 12 31 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_296 : sieve roster 1 [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 24 12 32 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_297 : sieve roster 1 [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 24 12 33 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_298 : sieve roster 1 [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem B3 : gpK [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 24 12 34 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_299 : sieve roster 1 [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B3
theorem B4 : gpK [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 24 12 35 [(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_300 : sieve roster 1 [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B4
theorem F60 : fee56 {0,1,2,3,6,12,24,36} 36 3 39 ≤ 7 := (cost_cut {0,1,2,3,6,12,24,36} 36 3 39 6 (by decide +kernel)).trans (by decide +kernel)
theorem C66 : cash [(36,3,39),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,36}) (by decide +kernel) C38 F60
theorem T7_302 : sieve roster 1 [(36,3,39),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C66 _) _) (by decide +kernel))
theorem F61 : fee56 {0,1,2,3,6,12,24} 24 24 48 ≤ 10 := (cost_basic {0,1,2,3,6,12,24} 24 24 48).trans (by decide +kernel)
theorem C67 : cash [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,3,6,12,24}) (by decide +kernel) C2 F61
theorem F62 : fee56 {0,1,2,3,6,12,24,48} 12 6 18 ≤ 7 := (cost_basic {0,1,2,3,6,12,24,48} 12 6 18).trans (by decide +kernel)
theorem C68 : cash [(12,6,18),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F62
theorem T7_307 : sieve roster 1 [(12,6,18),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C68 _) _) (by decide +kernel))
theorem C69 : cash [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F63 : fee56 {0,1,2,3,6,12,24,48} 12 12 13 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 12 12 13).trans (by decide +kernel)
theorem C70 : cash [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F63
theorem T7_308 : sieve roster 1 [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C70 _) _) (by decide +kernel))
theorem F64 : fee56 {0,1,2,3,6,12,24,48} 12 12 14 ≤ 6 := (cost_forced {0,1,2,3,6,12,24,48} 12 12 14).trans (by decide +kernel)
theorem C71 : cash [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F64
theorem T7_309 : sieve roster 1 [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C71 _) _) (by decide +kernel))
theorem F65 : fee56 {0,1,2,3,6,12,24,48} 12 12 15 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,48} 12 12 15).trans (by decide +kernel)
theorem C72 : cash [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F65
theorem T7_310 : sieve roster 1 [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C72 _) _) (by decide +kernel))
theorem F66 : fee56 {0,1,2,3,6,12,24,48} 12 12 16 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,48} 12 12 16).trans (by decide +kernel)
theorem C73 : cash [(12,12,16),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F66
theorem T7_311 : sieve roster 1 [(12,12,16),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C73 _) _) (by decide +kernel))
theorem F67 : fee56 {0,1,2,3,6,12,24,48} 12 12 17 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,48} 12 12 17).trans (by decide +kernel)
theorem C74 : cash [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F67
theorem T7_312 : sieve roster 1 [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C74 _) _) (by decide +kernel))
theorem B5 : gpK [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 12 19 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_314 : sieve roster 1 [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B5
theorem B6 : gpK [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 12 20 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_315 : sieve roster 1 [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 12 21 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_316 : sieve roster 1 [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 12 22 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_317 : sieve roster 1 [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem B9 : gpK [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=false := candidate_bad 12 12 23 [(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] (by decide +kernel)
theorem T7_318 : sieve roster 1 [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := illegal_prefix roster 1 B9
theorem F68 : fee56 {0,1,2,3,6,12,24,48} 24 3 27 ≤ 6 := (cost_cut {0,1,2,3,6,12,24,48} 24 3 27 6 (by decide +kernel)).trans (by decide +kernel)
theorem C75 : cash [(24,3,27),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F68
theorem T7_319 : sieve roster 1 [(24,3,27),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C75 _) _) (by decide +kernel))
theorem F69 : fee56 {0,1,2,3,6,12,24,48} 24 24 13 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 13).trans (by decide +kernel)
theorem C76 : cash [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F69
theorem T7_322 : sieve roster 1 [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C76 _) _) (by decide +kernel))
theorem F70 : fee56 {0,1,2,3,6,12,24,48} 24 24 14 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 14).trans (by decide +kernel)
theorem C77 : cash [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F70
theorem T7_323 : sieve roster 1 [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C77 _) _) (by decide +kernel))
theorem F71 : fee56 {0,1,2,3,6,12,24,48} 24 24 15 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 15).trans (by decide +kernel)
theorem C78 : cash [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F71
theorem T7_324 : sieve roster 1 [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C78 _) _) (by decide +kernel))
theorem F72 : fee56 {0,1,2,3,6,12,24,48} 24 24 16 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 16).trans (by decide +kernel)
theorem C79 : cash [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F72
theorem T7_325 : sieve roster 1 [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C79 _) _) (by decide +kernel))
theorem F73 : fee56 {0,1,2,3,6,12,24,48} 24 24 17 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 17).trans (by decide +kernel)
theorem C80 : cash [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F73
theorem T7_326 : sieve roster 1 [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C80 _) _) (by decide +kernel))
theorem F74 : fee56 {0,1,2,3,6,12,24,48} 24 24 18 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 18).trans (by decide +kernel)
theorem C81 : cash [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F74
theorem T7_327 : sieve roster 1 [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C81 _) _) (by decide +kernel))
theorem F75 : fee56 {0,1,2,3,6,12,24,48} 24 24 19 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 19).trans (by decide +kernel)
theorem C82 : cash [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F75
theorem T7_328 : sieve roster 1 [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C82 _) _) (by decide +kernel))
theorem F76 : fee56 {0,1,2,3,6,12,24,48} 24 24 20 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 20).trans (by decide +kernel)
theorem C83 : cash [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F76
theorem T7_329 : sieve roster 1 [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C83 _) _) (by decide +kernel))
theorem F77 : fee56 {0,1,2,3,6,12,24,48} 24 24 21 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 21).trans (by decide +kernel)
theorem C84 : cash [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F77
theorem T7_330 : sieve roster 1 [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C84 _) _) (by decide +kernel))
theorem F78 : fee56 {0,1,2,3,6,12,24,48} 24 24 22 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 22).trans (by decide +kernel)
theorem C85 : cash [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F78
theorem T7_331 : sieve roster 1 [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C85 _) _) (by decide +kernel))
theorem F79 : fee56 {0,1,2,3,6,12,24,48} 24 24 23 ≤ 5 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 23).trans (by decide +kernel)
theorem C86 : cash [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F79
theorem T7_332 : sieve roster 1 [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C86 _) _) (by decide +kernel))
theorem F80 : fee56 {0,1,2,3,6,12,24,48} 24 24 25 ≤ 6 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 25).trans (by decide +kernel)
theorem C87 : cash [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F80
theorem T7_333 : sieve roster 1 [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C87 _) _) (by decide +kernel))
theorem F81 : fee56 {0,1,2,3,6,12,24,48} 24 24 26 ≤ 7 := (cost_forced {0,1,2,3,6,12,24,48} 24 24 26).trans (by decide +kernel)
theorem C88 : cash [(24,24,26),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F81
theorem T7_334 : sieve roster 1 [(24,24,26),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C88 _) _) (by decide +kernel))
theorem F82 : fee56 {0,1,2,3,6,12,24,48} 48 2 50 ≤ 6 := (cost_cut {0,1,2,3,6,12,24,48} 48 2 50 3 (by decide +kernel)).trans (by decide +kernel)
theorem C89 : cash [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C69 F82
theorem T7_338 : sieve roster 1 [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C89 _) _) (by decide +kernel))
theorem F83 : fee56 {0,1,2,3,6,12,24,48} 48 3 51 ≤ 7 := (cost_cut {0,1,2,3,6,12,24,48} 48 3 51 6 (by decide +kernel)).trans (by decide +kernel)
theorem C90 : cash [(48,3,51),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,3,6,12,24,48}) (by decide +kernel) C67 F83
theorem T7_339 : sieve roster 1 [(48,3,51),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C90 _) _) (by decide +kernel))
theorem C91 : cash [(36,24,56),(36,24,60),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_27 : sieve roster 0 [(36,24,56),(36,24,60),(24,12,36),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_budget C91 (by decide +kernel)
theorem L8_28 : sieve roster 0 [(48,24,56),(48,24,72),(24,24,48),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := leaf_gram C69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_232 : sieve roster 1 [(24,18,42),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,42}) (ds:=[0,1,2,3,6,12,18,24,42]) (mx:=42) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_233 : sieve roster 1 [(24,24,48),(12,6,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,48}) (ds:=[0,1,2,3,6,12,18,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_244 : sieve roster 1 [(24,24,48),(12,12,14),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,14,24,48}) (ds:=[0,1,2,3,6,12,14,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_248 : sieve roster 1 [(24,15,39),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,24,39}) (ds:=[0,1,2,3,6,12,15,24,39]) (mx:=39) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_249 : sieve roster 1 [(24,24,48),(12,12,15),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,15,24,48}) (ds:=[0,1,2,3,6,12,15,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_251 : sieve roster 1 [(18,18,36),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,36}) (ds:=[0,1,2,3,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_253 : sieve roster 1 [(24,12,36),(12,12,18),(12,12,24),(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12,18,24,36}) (ds:=[0,1,2,3,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP27
end MF25.ChapterSix.Table56
end
