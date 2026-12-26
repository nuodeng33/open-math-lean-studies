import CutState
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
theorem Stage53 {S:Finset GateWord}
    (p8_91:sieve S 0 [(28,28,56),(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_92:sieve S 0 [(28,28,56),(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_93:sieve S 0 [(28,28,56),(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_94:sieve S 0 [(28,28,19),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_95:sieve S 0 [(28,28,20),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_96:sieve S 0 [(28,28,21),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_97:sieve S 0 [(28,28,22),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_98:sieve S 0 [(28,28,23),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_99:sieve S 0 [(28,28,24),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_100:sieve S 0 [(28,28,25),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_101:sieve S 0 [(28,28,26),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_102:sieve S 0 [(28,28,27),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_103:sieve S 0 [(28,28,29),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_104:sieve S 0 [(28,28,30),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_105:sieve S 0 [(28,28,32),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_106:sieve S 0 [(28,28,34),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_107:sieve S 0 [(28,28,35),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    (p8_108:sieve S 0 [(28,28,42),(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true)
    : sieve S 3 [(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
  have p7_552 : sieve S 1 [(20,20,40),(14,6,20),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20,40}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_553 : sieve S 1 [(21,14,35),(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,35}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_554 : sieve S 1 [(21,21,42),(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,42}) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_555 : sieve S 1 [(14,14,18),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,18,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_91
  have p7_556 : sieve S 1 [(14,14,20),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_92
  have p7_557 : sieve S 1 [(14,14,21),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21,28}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p8_93
  have p7_558 : sieve S 1 [(28,7,35),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,35}) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_559 : sieve S 1 [(28,14,42),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,42}) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl [] (by decide +kernel)
    simp
  have p7_560 : sieve S 1 [(28,28,56),(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28,56}) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl [(28,28,19),(28,28,20),(28,28,21),(28,28,22),(28,28,23),(28,28,24),(28,28,25),(28,28,26),(28,28,27),(28,28,29),(28,28,30),(28,28,32),(28,28,34),(28,28,35),(28,28,42)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p8_94
    · exact p8_95
    · exact p8_96
    · exact p8_97
    · exact p8_98
    · exact p8_99
    · exact p8_100
    · exact p8_101
    · exact p8_102
    · exact p8_103
    · exact p8_104
    · exact p8_105
    · exact p8_106
    · exact p8_107
    · exact p8_108
  have p6_165 : sieve S 2 [(14,6,20),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,20}) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(20,20,40)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact p7_552
  have p6_166 : sieve S 2 [(14,7,21),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,21}) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(21,14,35),(21,21,42)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact p7_553
    · exact p7_554
  have p6_167 : sieve S 2 [(14,14,28),(7,7,14),(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
    apply cut_state (D:={0,1,2,4,6,7,14,28}) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl [(14,14,18),(14,14,20),(14,14,21),(28,7,35),(28,14,42),(28,28,56)] (by decide +kernel)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p7_555
    · exact p7_556
    · exact p7_557
    · exact p7_558
    · exact p7_559
    · exact p7_560
  apply cut_state (D:={0,1,2,4,6,7,14}) (k:=13) (n:=5) (by decide +kernel) (by decide +kernel) rfl [(14,6,20),(14,7,21),(14,14,28)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact p6_165
  · exact p6_166
  · exact p6_167
#print axioms Stage53
end MF25.ChapterSix.Table56
