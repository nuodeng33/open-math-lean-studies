import QuickCut
import Deficit
import LeanSlice036_5
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem F78 : fee56 {0,1,2,4,6,12,24,36} 24 12 16 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 16).trans (by decide +kernel)
theorem C86 : cash [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F78
theorem T7_1112 : sieve roster 1 [(24,12,16),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C86 _) _) (by decide +kernel))
theorem F79 : fee56 {0,1,2,4,6,12,24,36} 24 12 17 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 17).trans (by decide +kernel)
theorem C87 : cash [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F79
theorem T7_1113 : sieve roster 1 [(24,12,17),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C87 _) _) (by decide +kernel))
theorem F80 : fee56 {0,1,2,4,6,12,24,36} 24 12 18 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 18).trans (by decide +kernel)
theorem C88 : cash [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F80
theorem T7_1114 : sieve roster 1 [(24,12,18),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C88 _) _) (by decide +kernel))
theorem F81 : fee56 {0,1,2,4,6,12,24,36} 24 12 19 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 19).trans (by decide +kernel)
theorem C89 : cash [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F81
theorem T7_1115 : sieve roster 1 [(24,12,19),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C89 _) _) (by decide +kernel))
theorem F82 : fee56 {0,1,2,4,6,12,24,36} 24 12 20 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 20).trans (by decide +kernel)
theorem C90 : cash [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F82
theorem T7_1116 : sieve roster 1 [(24,12,20),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C90 _) _) (by decide +kernel))
theorem F83 : fee56 {0,1,2,4,6,12,24,36} 24 12 21 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 21).trans (by decide +kernel)
theorem C91 : cash [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F83
theorem T7_1117 : sieve roster 1 [(24,12,21),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C91 _) _) (by decide +kernel))
theorem F84 : fee56 {0,1,2,4,6,12,24,36} 24 12 22 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 22).trans (by decide +kernel)
theorem C92 : cash [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F84
theorem T7_1118 : sieve roster 1 [(24,12,22),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C92 _) _) (by decide +kernel))
theorem F85 : fee56 {0,1,2,4,6,12,24,36} 24 12 23 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 23).trans (by decide +kernel)
theorem C93 : cash [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F85
theorem T7_1119 : sieve roster 1 [(24,12,23),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C93 _) _) (by decide +kernel))
theorem F86 : fee56 {0,1,2,4,6,12,24,36} 24 12 25 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 25).trans (by decide +kernel)
theorem C94 : cash [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F86
theorem T7_1120 : sieve roster 1 [(24,12,25),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C94 _) _) (by decide +kernel))
theorem F87 : fee56 {0,1,2,4,6,12,24,36} 24 12 26 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 26).trans (by decide +kernel)
theorem C95 : cash [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F87
theorem T7_1121 : sieve roster 1 [(24,12,26),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C95 _) _) (by decide +kernel))
theorem F88 : fee56 {0,1,2,4,6,12,24,36} 24 12 27 ≤ 7 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 27).trans (by decide +kernel)
theorem C96 : cash [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C74 F88
theorem T7_1122 : sieve roster 1 [(24,12,27),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C96 _) _) (by decide +kernel))
theorem B6 : gpK [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 29 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1124 : sieve roster 1 [(24,12,29),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B6
theorem B7 : gpK [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 31 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1126 : sieve roster 1 [(24,12,31),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B7
theorem B8 : gpK [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 32 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1127 : sieve roster 1 [(24,12,32),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B8
theorem B9 : gpK [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 33 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1128 : sieve roster 1 [(24,12,33),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B9
theorem B10 : gpK [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 34 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1129 : sieve roster 1 [(24,12,34),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B10
theorem B11 : gpK [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 24 12 35 [(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1130 : sieve roster 1 [(24,12,35),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B11
theorem F89 : fee56 {0,1,2,4,6,12,24,36} 36 2 38 ≤ 6 := (cost_cut {0,1,2,4,6,12,24,36} 36 2 38 4 (by decide +kernel)).trans (by decide +kernel)
theorem C97 : cash [(36,2,38),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F89
theorem T7_1132 : sieve roster 1 [(36,2,38),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C97 _) _) (by decide +kernel))
theorem C98 : cash [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 27 := (tab_basic _).trans (by decide +kernel)
theorem F90 : fee56 {0,1,2,4,6,12,24,48} 6 6 11 ≤ 5 := (cost_packed {0,1,2,4,6,12,24,48} 6 6 11 8 (by decide +kernel)).trans (by decide +kernel)
theorem C99 : cash [(6,6,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F90
theorem T7_1138 : sieve roster 1 [(6,6,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C99 _) _) (by decide +kernel))
theorem F91 : fee56 {0,1,2,4,6,12,24} 24 24 48 ≤ 10 := (cost_basic {0,1,2,4,6,12,24} 24 24 48).trans (by decide +kernel)
theorem C100 : cash [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 26 := tab_cons (D:={0,1,2,4,6,12,24}) (by decide +kernel) C2 F91
theorem F92 : fee56 {0,1,2,4,6,12,24,48} 12 4 16 ≤ 6 := (cost_basic {0,1,2,4,6,12,24,48} 12 4 16).trans (by decide +kernel)
theorem C101 : cash [(12,4,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F92
theorem T7_1139 : sieve roster 1 [(12,4,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C101 _) _) (by decide +kernel))
theorem F93 : fee56 {0,1,2,4,6,12,24,48} 12 12 11 ≤ 4 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 11).trans (by decide +kernel)
theorem C102 : cash [(12,12,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F93
theorem T7_1141 : sieve roster 1 [(12,12,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C102 _) _) (by decide +kernel))
theorem F94 : fee56 {0,1,2,4,6,12,24,48} 12 12 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 13).trans (by decide +kernel)
theorem C103 : cash [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F94
theorem T7_1142 : sieve roster 1 [(12,12,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C103 _) _) (by decide +kernel))
theorem F95 : fee56 {0,1,2,4,6,12,24,48} 12 12 14 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 14).trans (by decide +kernel)
theorem C104 : cash [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F95
theorem T7_1143 : sieve roster 1 [(12,12,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C104 _) _) (by decide +kernel))
theorem F96 : fee56 {0,1,2,4,6,12,24,48} 12 12 15 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 12 12 15).trans (by decide +kernel)
theorem C105 : cash [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F96
theorem T7_1144 : sieve roster 1 [(12,12,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C105 _) _) (by decide +kernel))
theorem B12 : gpK [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 17 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1146 : sieve roster 1 [(12,12,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B12
theorem B13 : gpK [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 19 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1148 : sieve roster 1 [(12,12,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B13
theorem B14 : gpK [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 20 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1149 : sieve roster 1 [(12,12,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B14
theorem B15 : gpK [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 21 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1150 : sieve roster 1 [(12,12,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B15
theorem B16 : gpK [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 22 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1151 : sieve roster 1 [(12,12,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B16
theorem B17 : gpK [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=false := candidate_bad 12 12 23 [(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] (by decide +kernel)
theorem T7_1152 : sieve roster 1 [(12,12,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := illegal_prefix roster 1 B17
theorem F97 : fee56 {0,1,2,4,6,12,24,48} 24 2 26 ≤ 5 := (cost_cut {0,1,2,4,6,12,24,48} 24 2 26 4 (by decide +kernel)).trans (by decide +kernel)
theorem C106 : cash [(24,2,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F97
theorem T7_1153 : sieve roster 1 [(24,2,26),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C106 _) _) (by decide +kernel))
theorem F98 : fee56 {0,1,2,4,6,12,24,48} 24 24 11 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 11).trans (by decide +kernel)
theorem C107 : cash [(24,24,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F98
theorem T7_1157 : sieve roster 1 [(24,24,11),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C107 _) _) (by decide +kernel))
theorem F99 : fee56 {0,1,2,4,6,12,24,48} 24 24 13 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 13).trans (by decide +kernel)
theorem C108 : cash [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F99
theorem T7_1158 : sieve roster 1 [(24,24,13),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C108 _) _) (by decide +kernel))
theorem F100 : fee56 {0,1,2,4,6,12,24,48} 24 24 14 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 14).trans (by decide +kernel)
theorem C109 : cash [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F100
theorem T7_1159 : sieve roster 1 [(24,24,14),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C109 _) _) (by decide +kernel))
theorem F101 : fee56 {0,1,2,4,6,12,24,48} 24 24 15 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 15).trans (by decide +kernel)
theorem C110 : cash [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F101
theorem T7_1160 : sieve roster 1 [(24,24,15),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C110 _) _) (by decide +kernel))
theorem F102 : fee56 {0,1,2,4,6,12,24,48} 24 24 16 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 16).trans (by decide +kernel)
theorem C111 : cash [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F102
theorem T7_1161 : sieve roster 1 [(24,24,16),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C111 _) _) (by decide +kernel))
theorem F103 : fee56 {0,1,2,4,6,12,24,48} 24 24 17 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 17).trans (by decide +kernel)
theorem C112 : cash [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F103
theorem T7_1162 : sieve roster 1 [(24,24,17),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C112 _) _) (by decide +kernel))
theorem F104 : fee56 {0,1,2,4,6,12,24,48} 24 24 18 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 18).trans (by decide +kernel)
theorem C113 : cash [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F104
theorem T7_1163 : sieve roster 1 [(24,24,18),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C113 _) _) (by decide +kernel))
theorem F105 : fee56 {0,1,2,4,6,12,24,48} 24 24 19 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 19).trans (by decide +kernel)
theorem C114 : cash [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F105
theorem T7_1164 : sieve roster 1 [(24,24,19),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C114 _) _) (by decide +kernel))
theorem F106 : fee56 {0,1,2,4,6,12,24,48} 24 24 20 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 20).trans (by decide +kernel)
theorem C115 : cash [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F106
theorem T7_1165 : sieve roster 1 [(24,24,20),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C115 _) _) (by decide +kernel))
theorem F107 : fee56 {0,1,2,4,6,12,24,48} 24 24 21 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 21).trans (by decide +kernel)
theorem C116 : cash [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F107
theorem T7_1166 : sieve roster 1 [(24,24,21),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C116 _) _) (by decide +kernel))
theorem F108 : fee56 {0,1,2,4,6,12,24,48} 24 24 22 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 22).trans (by decide +kernel)
theorem C117 : cash [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F108
end GP79
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP79
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1167 : sieve roster 1 [(24,24,22),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C117 _) _) (by decide +kernel))
theorem F109 : fee56 {0,1,2,4,6,12,24,48} 24 24 23 ≤ 5 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 23).trans (by decide +kernel)
theorem C118 : cash [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F109
theorem T7_1168 : sieve roster 1 [(24,24,23),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C118 _) _) (by decide +kernel))
theorem F110 : fee56 {0,1,2,4,6,12,24,48} 24 24 25 ≤ 6 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 25).trans (by decide +kernel)
theorem C119 : cash [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F110
theorem T7_1169 : sieve roster 1 [(24,24,25),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C119 _) _) (by decide +kernel))
theorem F111 : fee56 {0,1,2,4,6,12,24,48} 48 1 49 ≤ 5 := (cost_cut {0,1,2,4,6,12,24,48} 48 1 49 2 (by decide +kernel)).trans (by decide +kernel)
theorem C120 : cash [(48,1,49),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C98 F111
theorem T7_1174 : sieve roster 1 [(48,1,49),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C120 _) _) (by decide +kernel))
theorem F112 : fee56 {0,1,2,4,6,12,24,48} 48 2 50 ≤ 6 := (cost_cut {0,1,2,4,6,12,24,48} 48 2 50 4 (by decide +kernel)).trans (by decide +kernel)
theorem C121 : cash [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F112
theorem T7_1175 : sieve roster 1 [(48,2,50),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C121 _) _) (by decide +kernel))
theorem C122 : cash [(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 33 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F13
theorem F113 : fee56 {0,1,2,4,6,12,16,24,32} 32 24 56 ≤ 13 := (cost_basic {0,1,2,4,6,12,16,24,32} 32 24 56).trans (by decide +kernel)
theorem C123 : cash [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,24,32}) (by decide +kernel) C122 F113
theorem L8_241 : sieve roster 0 [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C123 (by decide +kernel)
theorem F114 : fee56 {0,1,2,4,6,12,16,24} 24 16 40 ≤ 11 := (cost_basic {0,1,2,4,6,12,16,24} 24 16 40).trans (by decide +kernel)
theorem C124 : cash [(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,16,24}) (by decide +kernel) C31 F114
theorem F115 : fee56 {0,1,2,4,6,12,16,24,40} 40 16 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,16,24,40} 40 16 56).trans (by decide +kernel)
theorem C125 : cash [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,16,24,40}) (by decide +kernel) C124 F115
theorem L8_243 : sieve roster 0 [(40,16,56),(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C125 (by decide +kernel)
theorem C126 : cash [(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 24 := (tab_basic _).trans (by decide +kernel)
theorem L8_245 : sieve roster 0 [(28,28,56),(28,24,52),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_246 : sieve roster 0 [(28,24,52),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_247 : sieve roster 0 [(28,28,17),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_248 : sieve roster 0 [(28,28,18),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_249 : sieve roster 0 [(28,28,19),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_250 : sieve roster 0 [(28,28,20),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_251 : sieve roster 0 [(28,28,21),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_252 : sieve roster 0 [(28,28,22),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_253 : sieve roster 0 [(28,28,23),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_254 : sieve roster 0 [(28,28,25),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_255 : sieve roster 0 [(28,28,26),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_256 : sieve roster 0 [(28,28,27),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_257 : sieve roster 0 [(28,28,29),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_258 : sieve roster 0 [(28,28,30),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_259 : sieve roster 0 [(28,28,31),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_260 : sieve roster 0 [(28,28,32),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_261 : sieve roster 0 [(28,28,33),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_262 : sieve roster 0 [(28,28,34),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_263 : sieve roster 0 [(28,28,35),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_264 : sieve roster 0 [(28,28,36),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_265 : sieve roster 0 [(28,28,37),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_266 : sieve roster 0 [(28,28,38),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_267 : sieve roster 0 [(28,28,39),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_268 : sieve roster 0 [(28,28,40),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_269 : sieve roster 0 [(28,28,41),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_270 : sieve roster 0 [(28,28,42),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_271 : sieve roster 0 [(28,28,43),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_272 : sieve roster 0 [(28,28,44),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_273 : sieve roster 0 [(28,28,45),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_274 : sieve roster 0 [(28,28,46),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_275 : sieve roster 0 [(28,28,47),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_276 : sieve roster 0 [(28,28,48),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_277 : sieve roster 0 [(28,28,52),(28,28,56),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F116 : fee56 {0,1,2,4,6,12,24,36} 24 12 28 ≤ 8 := (cost_forced {0,1,2,4,6,12,24,36} 24 12 28).trans (by decide +kernel)
theorem C127 : cash [(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,24,36}) (by decide +kernel) C76 F116
theorem F117 : fee56 {0,1,2,4,6,12,24,28,36} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,24,28,36} 28 28 56).trans (by decide +kernel)
theorem C128 : cash [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,24,28,36}) (by decide +kernel) C127 F117
theorem L8_279 : sieve roster 0 [(28,28,56),(24,12,28),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C128 (by decide +kernel)
theorem L8_280 : sieve roster 0 [(36,24,56),(36,24,60),(24,12,36),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem F118 : fee56 {0,1,2,4,6,12,24,48} 24 24 28 ≤ 8 := (cost_forced {0,1,2,4,6,12,24,48} 24 24 28).trans (by decide +kernel)
theorem C129 : cash [(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 34 := tab_cons (D:={0,1,2,4,6,12,24,48}) (by decide +kernel) C100 F118
theorem F119 : fee56 {0,1,2,4,6,12,24,28,48} 28 28 56 ≤ 12 := (cost_basic {0,1,2,4,6,12,24,28,48} 28 28 56).trans (by decide +kernel)
theorem C130 : cash [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,12,24,28,48}) (by decide +kernel) C129 F119
theorem L8_281 : sieve roster 0 [(28,28,56),(24,24,28),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C130 (by decide +kernel)
theorem C131 : cash [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)] ≤ 47 := (tab_basic _).trans (by decide +kernel)
theorem L8_282 : sieve roster 0 [(48,12,56),(48,12,60),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C131 (by decide +kernel)
theorem L8_283 : sieve roster 0 [(48,24,56),(48,24,72),(24,24,48),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem T7_1004 : sieve roster 1 [(24,24,48),(6,6,10),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10,12,24,48}) (ds:=[0,1,2,4,6,10,12,24,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1013 : sieve roster 1 [(24,16,40),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,40}) (ds:=[0,1,2,4,6,12,16,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1014 : sieve roster 1 [(24,24,48),(12,4,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1016 : sieve roster 1 [(18,18,36),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1018 : sieve roster 1 [(24,12,36),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1019 : sieve roster 1 [(24,18,42),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1020 : sieve roster 1 [(24,24,48),(12,6,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1030 : sieve roster 1 [(24,24,48),(12,12,13),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,13,24,48}) (ds:=[0,1,2,4,6,12,13,24,48]) (mx:=48) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1035 : sieve roster 1 [(24,14,38),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24,38}) (ds:=[0,1,2,4,6,12,14,24,38]) (mx:=38) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1036 : sieve roster 1 [(24,24,48),(12,12,14),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,14,24,48}) (ds:=[0,1,2,4,6,12,14,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1038 : sieve roster 1 [(16,16,32),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,32}) (ds:=[0,1,2,4,6,12,16,24,32]) (mx:=32) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(32,24,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_241
theorem T7_1041 : sieve roster 1 [(24,12,36),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,36}) (ds:=[0,1,2,4,6,12,16,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1042 : sieve roster 1 [(24,16,40),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,40}) (ds:=[0,1,2,4,6,12,16,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,16,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_243
theorem T7_1043 : sieve roster 1 [(24,24,48),(12,12,16),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,16,24,48}) (ds:=[0,1,2,4,6,12,16,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1044 : sieve roster 1 [(18,12,30),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,30}) (ds:=[0,1,2,4,6,12,18,24,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1045 : sieve roster 1 [(18,18,36),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1047 : sieve roster 1 [(24,6,30),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,30}) (ds:=[0,1,2,4,6,12,18,24,30]) (mx:=30) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1048 : sieve roster 1 [(24,12,36),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,36}) (ds:=[0,1,2,4,6,12,18,24,36]) (mx:=36) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1049 : sieve roster 1 [(24,18,42),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,42}) (ds:=[0,1,2,4,6,12,18,24,42]) (mx:=42) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1050 : sieve roster 1 [(24,24,48),(12,12,18),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,18,24,48}) (ds:=[0,1,2,4,6,12,18,24,48]) (mx:=48) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1056 : sieve roster 1 [(26,26,52),(24,2,26),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,26,52}) (ds:=[0,1,2,4,6,12,24,26,52]) (mx:=52) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1058 : sieve roster 1 [(24,24,48),(24,4,28),(12,12,24),(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12,24,28,48}) (ds:=[0,1,2,4,6,12,24,28,48]) (mx:=48) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
end GP79
end MF25.ChapterSix.Table56
