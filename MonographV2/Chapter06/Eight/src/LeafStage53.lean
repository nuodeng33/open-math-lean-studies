import LeafTools
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
private theorem C0 : cash [(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 23 := (tab_basic _).trans (by decide +kernel)
private theorem F0 : fee56 {0,1,2,4,6,7,14,28} 14 14 18 ≤ 8 := (cost_forced {0,1,2,4,6,7,14,28} 14 14 18).trans (by decide +kernel)
private theorem C1 : cash [(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,6,7,14,28}) (by decide +kernel) C0 F0
private theorem F1 : fee56 {0,1,2,4,6,7,14,18,28} 28 28 56 ≤ 14 := (cost_basic {0,1,2,4,6,7,14,18,28} 28 28 56).trans (by decide +kernel)
private theorem C2 : cash [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 45 := tab_cons (D:={0,1,2,4,6,7,14,18,28}) (by decide +kernel) C1 F1
theorem L8_91 : sieve roster 0 [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C2 (by decide +kernel)
private theorem F2 : fee56 {0,1,2,4,6,7,14,28} 14 14 20 ≤ 9 := (cost_forced {0,1,2,4,6,7,14,28} 14 14 20).trans (by decide +kernel)
private theorem C3 : cash [(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,6,7,14,28}) (by decide +kernel) C0 F2
private theorem F3 : fee56 {0,1,2,4,6,7,14,20,28} 28 28 56 ≤ 14 := (cost_basic {0,1,2,4,6,7,14,20,28} 28 28 56).trans (by decide +kernel)
private theorem C4 : cash [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)] ≤ 46 := tab_cons (D:={0,1,2,4,6,7,14,20,28}) (by decide +kernel) C3 F3
theorem L8_92 : sieve roster 0 [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_budget C4 (by decide +kernel)
theorem L8_93 : sieve roster 0 [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_mem (by decide +kernel)
theorem L8_94 : sieve roster 0 [(28,28,19),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_95 : sieve roster 0 [(28,28,20),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_96 : sieve roster 0 [(28,28,21),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_97 : sieve roster 0 [(28,28,22),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_98 : sieve roster 0 [(28,28,23),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_99 : sieve roster 0 [(28,28,24),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_100 : sieve roster 0 [(28,28,25),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_101 : sieve roster 0 [(28,28,26),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_102 : sieve roster 0 [(28,28,27),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_103 : sieve roster 0 [(28,28,29),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_104 : sieve roster 0 [(28,28,30),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_105 : sieve roster 0 [(28,28,32),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_106 : sieve roster 0 [(28,28,34),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_107 : sieve roster 0 [(28,28,35),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem L8_108 : sieve roster 0 [(28,28,42),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := leaf_gram C0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms L8_108
end MF25.ChapterSix.Table56
