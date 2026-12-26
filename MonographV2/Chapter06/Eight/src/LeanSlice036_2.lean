import QuickCut
import Deficit
import LeanSlice036_1
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem B0 : gpK [(16,12,25),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 25 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2375 : sieve roster 1 [(16,12,25),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B0
theorem B1 : gpK [(16,12,26),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 26 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2376 : sieve roster 1 [(16,12,26),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B1
theorem B2 : gpK [(16,12,27),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=false := candidate_bad 16 12 27 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_2377 : sieve roster 1 [(16,12,27),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B2
theorem F40 : fee56 {0,1,2,4,8,12,16,28} 28 4 32 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 28 4 32).trans (by decide +kernel)
theorem C49 : cash [(28,4,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F40
theorem T7_2379 : sieve roster 1 [(28,4,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C49 _) _) (by decide +kernel))
theorem F41 : fee56 {0,1,2,4,8,12,16} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16} 16 16 32).trans (by decide +kernel)
theorem C50 : cash [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F41
theorem F42 : fee56 {0,1,2,4,8,12,16,32} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16,32} 12 8 20).trans (by decide +kernel)
theorem C51 : cash [(12,8,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F42
theorem T7_2384 : sieve roster 1 [(12,8,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C51 _) _) (by decide +kernel))
theorem F43 : fee56 {0,1,2,4,8,12,16,32} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16,32} 16 4 20).trans (by decide +kernel)
theorem C52 : cash [(16,4,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F43
theorem T7_2386 : sieve roster 1 [(16,4,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C52 _) _) (by decide +kernel))
theorem C53 : cash [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 26 := (tab_basic _).trans (by decide +kernel)
theorem F44 : fee56 {0,1,2,4,8,12,16,32} 16 16 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 13).trans (by decide +kernel)
theorem C54 : cash [(16,16,13),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F44
theorem T7_2389 : sieve roster 1 [(16,16,13),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C54 _) _) (by decide +kernel))
theorem F45 : fee56 {0,1,2,4,8,12,16,32} 16 16 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 14).trans (by decide +kernel)
theorem C55 : cash [(16,16,14),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F45
theorem T7_2390 : sieve roster 1 [(16,16,14),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C55 _) _) (by decide +kernel))
theorem F46 : fee56 {0,1,2,4,8,12,16,32} 16 16 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 15).trans (by decide +kernel)
theorem C56 : cash [(16,16,15),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F46
theorem T7_2391 : sieve roster 1 [(16,16,15),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C56 _) _) (by decide +kernel))
theorem F47 : fee56 {0,1,2,4,8,12,16,32} 16 16 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 17).trans (by decide +kernel)
theorem C57 : cash [(16,16,17),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F47
theorem T7_2392 : sieve roster 1 [(16,16,17),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C57 _) _) (by decide +kernel))
theorem F48 : fee56 {0,1,2,4,8,12,16,32} 16 16 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 18).trans (by decide +kernel)
theorem C58 : cash [(16,16,18),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F48
theorem T7_2393 : sieve roster 1 [(16,16,18),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C58 _) _) (by decide +kernel))
theorem F49 : fee56 {0,1,2,4,8,12,16,32} 16 16 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,32} 16 16 19).trans (by decide +kernel)
theorem C59 : cash [(16,16,19),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F49
theorem T7_2394 : sieve roster 1 [(16,16,19),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C59 _) _) (by decide +kernel))
theorem F50 : fee56 {0,1,2,4,8,12,16,32} 32 2 34 ≤ 6 := (cost_cut {0,1,2,4,8,12,16,32} 32 2 34 4 (by decide +kernel)).trans (by decide +kernel)
theorem C60 : cash [(32,2,34),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C53 F50
theorem T7_2401 : sieve roster 1 [(32,2,34),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C60 _) _) (by decide +kernel))
theorem F51 : fee56 {0,1,2,4,8,12,16,20} 20 16 36 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,20} 20 16 36).trans (by decide +kernel)
theorem C61 : cash [(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F51
theorem F52 : fee56 {0,1,2,4,8,12,16,20,36} 36 20 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,20,36} 36 20 56).trans (by decide +kernel)
theorem C62 : cash [(36,20,56),(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,36}) (by decide +kernel) C61 F52
theorem L8_714 : sieve roster 0 [(36,20,56),(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C62 (by decide +kernel)
theorem F53 : fee56 {0,1,2,4,8,12,16,20} 20 20 40 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,20} 20 20 40).trans (by decide +kernel)
theorem C63 : cash [(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F53
theorem F54 : fee56 {0,1,2,4,8,12,16,20,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,20,40} 40 16 56).trans (by decide +kernel)
theorem C64 : cash [(40,16,56),(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,40}) (by decide +kernel) C63 F54
theorem L8_715 : sieve roster 0 [(40,16,56),(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C64 (by decide +kernel)
theorem F55 : fee56 {0,1,2,4,8,12,16,24} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,24} 16 16 32).trans (by decide +kernel)
theorem C65 : cash [(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F55
theorem F56 : fee56 {0,1,2,4,8,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,8,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C66 : cash [(32,24,56),(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C65 F56
theorem L8_717 : sieve roster 0 [(32,24,56),(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C66 (by decide +kernel)
theorem F57 : fee56 {0,1,2,4,8,12,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,24} 24 16 40).trans (by decide +kernel)
theorem C67 : cash [(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F57
theorem F58 : fee56 {0,1,2,4,8,12,16,24,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,24,40} 40 16 56).trans (by decide +kernel)
theorem C68 : cash [(40,16,56),(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,40}) (by decide +kernel) C67 F58
theorem L8_718 : sieve roster 0 [(40,16,56),(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C68 (by decide +kernel)
theorem C69 : cash [(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F51
theorem C70 : cash [(36,20,56),(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,36}) (by decide +kernel) C69 F52
theorem L8_719 : sieve roster 0 [(36,20,56),(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C70 (by decide +kernel)
theorem C71 : cash [(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F53
theorem C72 : cash [(40,16,56),(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,20,40}) (by decide +kernel) C71 F54
theorem L8_720 : sieve roster 0 [(40,16,56),(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C72 (by decide +kernel)
theorem C73 : cash [(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F55
theorem C74 : cash [(32,24,56),(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C73 F56
theorem L8_722 : sieve roster 0 [(32,24,56),(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C74 (by decide +kernel)
theorem C75 : cash [(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F57
theorem C76 : cash [(40,16,56),(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,40}) (by decide +kernel) C75 F58
theorem L8_723 : sieve roster 0 [(40,16,56),(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C76 (by decide +kernel)
theorem L8_735 : sieve roster 0 [(28,28,56),(16,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_739 : sieve roster 0 [(28,28,56),(16,16,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_740 : sieve roster 0 [(28,28,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F59 : fee56 {0,1,2,4,8,12,16,28} 28 12 40 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,28} 28 12 40).trans (by decide +kernel)
theorem C77 : cash [(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F59
theorem F60 : fee56 {0,1,2,4,8,12,16,28,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,28,40} 40 16 56).trans (by decide +kernel)
theorem C78 : cash [(40,16,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,40}) (by decide +kernel) C77 F60
theorem L8_741 : sieve roster 0 [(40,16,56),(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C78 (by decide +kernel)
theorem L8_742 : sieve roster 0 [(28,28,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F61 : fee56 {0,1,2,4,8,12,16,28} 28 16 44 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,28} 28 16 44).trans (by decide +kernel)
theorem C79 : cash [(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F61
theorem F62 : fee56 {0,1,2,4,8,12,16,28,44} 44 12 56 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,28,44} 44 12 56).trans (by decide +kernel)
theorem C80 : cash [(44,12,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,44}) (by decide +kernel) C79 F62
theorem L8_743 : sieve roster 0 [(44,12,56),(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C80 (by decide +kernel)
theorem L8_744 : sieve roster 0 [(16,16,32),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_745 : sieve roster 0 [(28,12,40),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_746 : sieve roster 0 [(28,16,44),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_747 : sieve roster 0 [(28,28,17),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_748 : sieve roster 0 [(28,28,18),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_749 : sieve roster 0 [(28,28,19),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_750 : sieve roster 0 [(28,28,20),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_751 : sieve roster 0 [(28,28,21),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_752 : sieve roster 0 [(28,28,22),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_753 : sieve roster 0 [(28,28,23),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_754 : sieve roster 0 [(28,28,24),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_755 : sieve roster 0 [(28,28,25),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_756 : sieve roster 0 [(28,28,26),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_757 : sieve roster 0 [(28,28,27),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_758 : sieve roster 0 [(28,28,29),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_759 : sieve roster 0 [(28,28,30),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_760 : sieve roster 0 [(28,28,31),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_761 : sieve roster 0 [(28,28,32),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_762 : sieve roster 0 [(28,28,36),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_763 : sieve roster 0 [(28,28,40),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_764 : sieve roster 0 [(28,28,44),(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_gram C39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F63 : fee56 {0,1,2,4,8,12,16,32} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 12 12 24).trans (by decide +kernel)
theorem C81 : cash [(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F63
theorem C82 : cash [(32,24,56),(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C81 F56
theorem L8_765 : sieve roster 0 [(32,24,56),(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C82 (by decide +kernel)
theorem F64 : fee56 {0,1,2,4,8,12,16,32} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,32} 16 8 24).trans (by decide +kernel)
theorem C83 : cash [(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F64
theorem C84 : cash [(32,24,56),(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,24,32}) (by decide +kernel) C83 F56
theorem L8_766 : sieve roster 0 [(32,24,56),(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C84 (by decide +kernel)
theorem F65 : fee56 {0,1,2,4,8,12,16,32} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 16 12 28).trans (by decide +kernel)
theorem C85 : cash [(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F65
theorem F66 : fee56 {0,1,2,4,8,12,16,28,32} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,28,32} 28 28 56).trans (by decide +kernel)
theorem C86 : cash [(28,28,56),(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,28,32}) (by decide +kernel) C85 F66
theorem L8_767 : sieve roster 0 [(28,28,56),(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C86 (by decide +kernel)
theorem L8_768 : sieve roster 0 [(32,24,56),(16,16,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_769 : sieve roster 0 [(28,28,56),(16,16,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem F67 : fee56 {0,1,2,4,8,12,16,32} 32 8 40 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,32} 32 8 40).trans (by decide +kernel)
end GP145
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C87 : cash [(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F67
theorem F68 : fee56 {0,1,2,4,8,12,16,32,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,8,12,16,32,40} 40 16 56).trans (by decide +kernel)
theorem C88 : cash [(40,16,56),(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,40}) (by decide +kernel) C87 F68
theorem L8_770 : sieve roster 0 [(40,16,56),(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C88 (by decide +kernel)
theorem F69 : fee56 {0,1,2,4,8,12,16,32} 32 12 44 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32} 32 12 44).trans (by decide +kernel)
theorem C89 : cash [(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 35 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F69
theorem F70 : fee56 {0,1,2,4,8,12,16,32,44} 44 12 56 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,32,44} 44 12 56).trans (by decide +kernel)
theorem C90 : cash [(44,12,56),(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,44}) (by decide +kernel) C89 F70
theorem L8_771 : sieve roster 0 [(44,12,56),(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C90 (by decide +kernel)
theorem F71 : fee56 {0,1,2,4,8,12,16,32} 32 16 48 ≤ 11 := (cost_basic {0,1,2,4,8,12,16,32} 32 16 48).trans (by decide +kernel)
theorem C91 : cash [(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 36 := tab_cons (D:={0,1,2,4,8,12,16,32}) (by decide +kernel) C50 F71
theorem F72 : fee56 {0,1,2,4,8,12,16,32,48} 48 8 56 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,32,48} 48 8 56).trans (by decide +kernel)
theorem C92 : cash [(48,8,56),(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,8,12,16,32,48}) (by decide +kernel) C91 F72
theorem L8_772 : sieve roster 0 [(48,8,56),(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := leaf_budget C92 (by decide +kernel)
theorem T7_2323 : sieve roster 1 [(16,16,32),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16,32}) (ds:=[0,1,2,4,8,11,12,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2325 : sieve roster 1 [(16,16,32),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16,32}) (ds:=[0,1,2,4,8,12,13,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2327 : sieve roster 1 [(16,16,32),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2329 : sieve roster 1 [(16,16,32),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2337 : sieve roster 1 [(16,16,32),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16,32}) (ds:=[0,1,2,4,8,12,14,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2339 : sieve roster 1 [(16,16,32),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16,32}) (ds:=[0,1,2,4,8,12,15,16,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2342 : sieve roster 1 [(20,16,36),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_714
theorem T7_2343 : sieve roster 1 [(20,20,40),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_715
theorem T7_2345 : sieve roster 1 [(16,16,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_717
theorem T7_2347 : sieve roster 1 [(24,12,36),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2348 : sieve roster 1 [(24,16,40),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_718
theorem T7_2349 : sieve roster 1 [(24,24,48),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2355 : sieve roster 1 [(20,16,36),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,36}) (ds:=[0,1,2,4,8,12,16,20,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(36,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_719
theorem T7_2356 : sieve roster 1 [(20,20,40),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_720
theorem T7_2358 : sieve roster 1 [(16,16,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_722
theorem T7_2360 : sieve roster 1 [(24,12,36),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,36}) (ds:=[0,1,2,4,8,12,16,24,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2361 : sieve roster 1 [(24,16,40),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,40}) (ds:=[0,1,2,4,8,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_723
theorem T7_2362 : sieve roster 1 [(24,24,48),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,48}) (ds:=[0,1,2,4,8,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2374 : sieve roster 1 [(16,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,28}) (ds:=[0,1,2,4,8,12,16,24,28]) (mx:=28) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_735
theorem T7_2378 : sieve roster 1 [(16,16,32),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_739
theorem T7_2380 : sieve roster 1 [(28,8,36),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,36}) (ds:=[0,1,2,4,8,12,16,28,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2381 : sieve roster 1 [(28,12,40),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,40}) (ds:=[0,1,2,4,8,12,16,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_740
  · exact L8_741
theorem T7_2382 : sieve roster 1 [(28,16,44),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,44}) (ds:=[0,1,2,4,8,12,16,28,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56),(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact L8_742
  · exact L8_743
theorem T7_2383 : sieve roster 1 [(28,28,56),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,56}) (ds:=[0,1,2,4,8,12,16,28,56]) (mx:=56) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(28,12,40),(28,16,44),(28,28,17),(28,28,18),(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,31),(28,28,32),(28,28,36),(28,28,40),(28,28,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact L8_744
  · exact L8_745
  · exact L8_746
  · exact L8_747
  · exact L8_748
  · exact L8_749
  · exact L8_750
  · exact L8_751
  · exact L8_752
  · exact L8_753
  · exact L8_754
  · exact L8_755
  · exact L8_756
  · exact L8_757
  · exact L8_758
  · exact L8_759
  · exact L8_760
  · exact L8_761
  · exact L8_762
  · exact L8_763
  · exact L8_764
theorem T7_2385 : sieve roster 1 [(12,12,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_765
theorem T7_2387 : sieve roster 1 [(16,8,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_766
theorem T7_2388 : sieve roster 1 [(16,12,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_767
theorem T7_2395 : sieve roster 1 [(16,16,20),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,32}) (ds:=[0,1,2,4,8,12,16,20,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2396 : sieve roster 1 [(16,16,21),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,21,32}) (ds:=[0,1,2,4,8,12,16,21,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2397 : sieve roster 1 [(16,16,22),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,22,32}) (ds:=[0,1,2,4,8,12,16,22,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2398 : sieve roster 1 [(16,16,23),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,23,32}) (ds:=[0,1,2,4,8,12,16,23,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2399 : sieve roster 1 [(16,16,24),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24,32}) (ds:=[0,1,2,4,8,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_768
theorem T7_2400 : sieve roster 1 [(16,16,28),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28,32}) (ds:=[0,1,2,4,8,12,16,28,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_769
theorem T7_2402 : sieve roster 1 [(32,4,36),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,36}) (ds:=[0,1,2,4,8,12,16,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_2403 : sieve roster 1 [(32,8,40),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,40}) (ds:=[0,1,2,4,8,12,16,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_770
theorem T7_2404 : sieve roster 1 [(32,12,44),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,44}) (ds:=[0,1,2,4,8,12,16,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(44,12,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_771
theorem T7_2405 : sieve roster 1 [(32,16,48),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,48}) (ds:=[0,1,2,4,8,12,16,32,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(48,8,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_772
theorem T7_2406 : sieve roster 1 [(32,32,64),(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32,64}) (ds:=[0,1,2,4,8,12,16,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_633 : sieve roster 2 [(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,16}) (ds:=[0,1,2,4,8,11,12,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2322
  · exact T7_2323
theorem T6_634 : sieve roster 2 [(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,16}) (ds:=[0,1,2,4,8,12,13,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,13,29),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2324
  · exact T7_2325
theorem T6_635 : sieve roster 2 [(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2326
  · exact T7_2327
theorem T6_636 : sieve roster 2 [(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,15,31),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2328
  · exact T7_2329
theorem T6_641 : sieve roster 2 [(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,16}) (ds:=[0,1,2,4,8,12,14,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,14,30),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2336
  · exact T7_2337
theorem T6_642 : sieve roster 2 [(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,16}) (ds:=[0,1,2,4,8,12,15,16]) (mx:=16) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,15,31),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_2338
  · exact T7_2339
end GP145
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T6_643 : sieve roster 2 [(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2340
  · exact T7_2341
  · exact T7_2342
  · exact T7_2343
theorem T6_644 : sieve roster 2 [(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2344
  · exact T7_2345
  · exact T7_2346
  · exact T7_2347
  · exact T7_2348
  · exact T7_2349
theorem T6_647 : sieve roster 2 [(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_2353
  · exact T7_2354
  · exact T7_2355
  · exact T7_2356
theorem T6_648 : sieve roster 2 [(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,24}) (ds:=[0,1,2,4,8,12,16,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,12,28),(16,16,32),(24,8,32),(24,12,36),(24,16,40),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2357
  · exact T7_2358
  · exact T7_2359
  · exact T7_2360
  · exact T7_2361
  · exact T7_2362
theorem T6_649 : sieve roster 2 [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,28}) (ds:=[0,1,2,4,8,12,16,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(16,8,24),(16,12,14),(16,12,15),(16,12,17),(16,12,18),(16,12,19),(16,12,20),(16,12,21),(16,12,22),(16,12,23),(16,12,24),(16,12,25),(16,12,26),(16,12,27),(16,16,32),(28,4,32),(28,8,36),(28,12,40),(28,16,44),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2363
  · exact T7_2364
  · exact T7_2365
  · exact T7_2366
  · exact T7_2367
  · exact T7_2368
  · exact T7_2369
  · exact T7_2370
  · exact T7_2371
  · exact T7_2372
  · exact T7_2373
  · exact T7_2374
  · exact T7_2375
  · exact T7_2376
  · exact T7_2377
  · exact T7_2378
  · exact T7_2379
  · exact T7_2380
  · exact T7_2381
  · exact T7_2382
  · exact T7_2383
theorem T6_650 : sieve roster 2 [(16,16,32),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,32}) (ds:=[0,1,2,4,8,12,16,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,20),(12,12,24),(16,4,20),(16,8,24),(16,12,28),(16,16,13),(16,16,14),(16,16,15),(16,16,17),(16,16,18),(16,16,19),(16,16,20),(16,16,21),(16,16,22),(16,16,23),(16,16,24),(16,16,28),(32,2,34),(32,4,36),(32,8,40),(32,12,44),(32,16,48),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_2384
  · exact T7_2385
  · exact T7_2386
  · exact T7_2387
  · exact T7_2388
  · exact T7_2389
  · exact T7_2390
  · exact T7_2391
  · exact T7_2392
  · exact T7_2393
  · exact T7_2394
  · exact T7_2395
  · exact T7_2396
  · exact T7_2397
  · exact T7_2398
  · exact T7_2399
  · exact T7_2400
  · exact T7_2401
  · exact T7_2402
  · exact T7_2403
  · exact T7_2404
  · exact T7_2405
  · exact T7_2406
theorem T5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16}) (ds:=[0,1,2,4,8,12,16]) (mx:=16) (k:=15) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,10),(8,4,11),(8,8,10),(8,8,11),(8,8,13),(8,8,14),(8,8,15),(12,2,14),(12,4,10),(12,4,11),(12,4,13),(12,4,14),(12,4,15),(12,8,20),(12,12,24),(16,1,17),(16,2,18),(16,4,20),(16,8,24),(16,12,28),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_630
  · exact T6_631
  · exact T6_632
  · exact T6_633
  · exact T6_634
  · exact T6_635
  · exact T6_636
  · exact T6_637
  · exact T6_638
  · exact T6_639
  · exact T6_640
  · exact T6_641
  · exact T6_642
  · exact T6_643
  · exact T6_644
  · exact T6_645
  · exact T6_646
  · exact T6_647
  · exact T6_648
  · exact T6_649
  · exact T6_650
theorem row5_145 : sieve roster 3 [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := T5_145
end GP145
end MF25.ChapterSix.Table56
