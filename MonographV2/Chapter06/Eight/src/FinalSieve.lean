import QuickCut
import SieveRow000
import SieveRow001
import SieveRow002
import SieveRow003
import SieveRow004
import SieveRow005
import SieveRow006
import SieveRow007
import SieveRow008
import SieveRow009
import SieveRow010
import SieveRow011
import SieveRow012
import SieveRow013
import SieveRow014
import SieveRow015
import SieveRow016
import SieveRow017
import SieveRow018
import SieveRow019
import SieveRow020
import SieveRow021
import SieveRow032
import SieveRow033
import SieveRow034
import SieveRow035
import SieveRow036
import SieveRow037
namespace MF25.ChapterSix.Table56
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
theorem row4_0 : sieve roster 4 [(4,4,8),(2,2,4),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_0
theorem row4_1 : sieve roster 4 [(4,4,8),(3,1,4),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_1
theorem row4_2 : sieve roster 4 [(5,2,7),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,7}) (ds:=[0,1,2,3,5,7]) (mx:=7) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_2
theorem row4_3 : sieve roster 4 [(5,3,8),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,8}) (ds:=[0,1,2,3,5,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,5,13),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact row5_3
  · exact row5_4
theorem row4_4 : sieve roster 4 [(5,5,10),(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,10}) (ds:=[0,1,2,3,5,10]) (mx:=10) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(10,2,12),(10,3,13),(10,5,15),(10,10,20)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_5
  · exact row5_6
  · exact row5_7
  · exact row5_8
theorem row4_5 : sieve roster 4 [(3,2,5),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,6}) (ds:=[0,1,2,3,5,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_6 : sieve roster 4 [(3,3,5),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5,6}) (ds:=[0,1,2,3,5,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_7 : sieve roster 4 [(6,1,7),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,7}) (ds:=[0,1,2,3,6,7]) (mx:=7) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(7,6,13),(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact row5_9
  · exact row5_10
theorem row4_8 : sieve roster 4 [(6,2,8),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,8}) (ds:=[0,1,2,3,6,8]) (mx:=8) (k:=5) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(8,6,14),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row5_11
  · exact row5_12
  · exact row5_13
theorem row4_9 : sieve roster 4 [(6,3,9),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,9}) (ds:=[0,1,2,3,6,9]) (mx:=9) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(9,2,11),(9,3,12),(9,6,15),(9,9,18)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact row5_14
  · exact row5_15
  · exact row5_16
  · exact row5_17
  · exact row5_18
theorem row4_10 : sieve roster 4 [(6,6,12),(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6,12}) (ds:=[0,1,2,3,6,12]) (mx:=12) (k:=8) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,2,8),(6,3,9),(6,6,8),(6,6,9),(12,1,13),(12,2,14),(12,3,15),(12,6,18),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_19
  · exact row5_20
  · exact row5_21
  · exact row5_22
  · exact row5_23
  · exact row5_24
  · exact row5_25
  · exact row5_26
  · exact row5_27
theorem row4_11 : sieve roster 4 [(4,3,7),(2,1,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,7}) (ds:=[0,1,2,3,4,7]) (mx:=7) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_28
theorem row4_12 : sieve roster 4 [(4,4,8),(2,1,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_29
theorem row4_13 : sieve roster 4 [(4,3,7),(2,2,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,7}) (ds:=[0,1,2,3,4,7]) (mx:=7) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_30
theorem row4_14 : sieve roster 4 [(4,4,8),(2,2,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_31
theorem row4_15 : sieve roster 4 [(4,2,6),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,6}) (ds:=[0,1,2,4,5,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_16 : sieve roster 4 [(4,4,8),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8}) (ds:=[0,1,2,4,5,8]) (mx:=8) (k:=5) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,5,13),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row5_32
  · exact row5_33
  · exact row5_34
theorem row4_17 : sieve roster 4 [(5,1,6),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,6}) (ds:=[0,1,2,4,5,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_18 : sieve roster 4 [(5,2,7),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,7}) (ds:=[0,1,2,4,5,7]) (mx:=7) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_35
theorem row4_19 : sieve roster 4 [(5,4,9),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,9}) (ds:=[0,1,2,4,5,9]) (mx:=9) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(9,2,11),(9,4,13),(9,5,14),(9,9,18)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_36
  · exact row5_37
  · exact row5_38
  · exact row5_39
theorem row4_20 : sieve roster 4 [(5,5,10),(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,10}) (ds:=[0,1,2,4,5,10]) (mx:=10) (k:=7) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(5,4,9),(5,5,9),(10,1,11),(10,2,12),(10,4,14),(10,5,15),(10,10,20)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_40
  · exact row5_41
  · exact row5_42
  · exact row5_43
  · exact row5_44
  · exact row5_45
  · exact row5_46
theorem row4_21 : sieve roster 4 [(2,1,3),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,6}) (ds:=[0,1,2,3,4,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_22 : sieve roster 4 [(2,2,3),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,6}) (ds:=[0,1,2,3,4,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_23 : sieve roster 4 [(4,1,5),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,6}) (ds:=[0,1,2,4,5,6]) (mx:=6) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_24 : sieve roster 4 [(4,2,3),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,6}) (ds:=[0,1,2,3,4,6]) (mx:=6) (k:=3) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_25 : sieve roster 4 [(4,2,5),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,6}) (ds:=[0,1,2,4,5,6]) (mx:=6) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem row4_26 : sieve roster 4 [(4,4,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8}) (ds:=[0,1,2,4,6,8]) (mx:=8) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(8,4,12),(8,6,14),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_47
  · exact row5_48
  · exact row5_49
  · exact row5_50
theorem row4_27 : sieve roster 4 [(6,1,7),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,7}) (ds:=[0,1,2,4,6,7]) (mx:=7) (k:=5) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(7,6,13),(7,7,14)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row5_51
  · exact row5_52
  · exact row5_53
theorem row4_28 : sieve roster 4 [(6,2,8),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8}) (ds:=[0,1,2,4,6,8]) (mx:=8) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(8,4,12),(8,6,14),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_54
  · exact row5_55
  · exact row5_56
  · exact row5_57
theorem row4_29 : sieve roster 4 [(6,4,10),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,10}) (ds:=[0,1,2,4,6,10]) (mx:=10) (k:=8) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,8),(6,2,8),(6,4,8),(6,4,9),(6,6,12),(10,1,11),(10,2,12),(10,4,14),(10,6,16),(10,10,20)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_58
  · exact row5_59
  · exact row5_60
  · exact row5_61
  · exact row5_62
  · exact row5_63
  · exact row5_64
  · exact row5_65
  · exact row5_66
  · exact row5_67
theorem row4_30 : sieve roster 4 [(6,6,12),(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,12}) (ds:=[0,1,2,4,6,12]) (mx:=12) (k:=9) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,8),(6,1,7),(6,2,8),(6,4,10),(6,6,7),(6,6,8),(6,6,10),(12,1,13),(12,2,14),(12,4,16),(12,6,18),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_68
  · exact row5_69
  · exact row5_70
  · exact row5_71
  · exact row5_72
  · exact row5_73
  · exact row5_74
  · exact row5_75
  · exact row5_76
  · exact row5_77
  · exact row5_78
  · exact row5_79
theorem row4_31 : sieve roster 4 [(2,1,3),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_80
theorem row4_32 : sieve roster 4 [(2,2,3),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_81
theorem row4_33 : sieve roster 4 [(4,1,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8}) (ds:=[0,1,2,4,5,8]) (mx:=8) (k:=5) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,5,13),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row5_82
  · exact row5_83
  · exact row5_84
theorem row4_34 : sieve roster 4 [(4,2,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8}) (ds:=[0,1,2,4,6,8]) (mx:=8) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(8,4,12),(8,6,14),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_85
  · exact row5_86
  · exact row5_87
  · exact row5_88
theorem row4_35 : sieve roster 4 [(4,4,3),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4,8}) (ds:=[0,1,2,3,4,8]) (mx:=8) (k:=4) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row5_89
theorem row4_36 : sieve roster 4 [(4,4,5),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5,8}) (ds:=[0,1,2,4,5,8]) (mx:=8) (k:=5) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,12),(8,5,13),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row5_90
  · exact row5_91
  · exact row5_92
theorem row4_37 : sieve roster 4 [(4,4,6),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6,8}) (ds:=[0,1,2,4,6,8]) (mx:=8) (k:=6) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(6,6,12),(8,4,12),(8,6,14),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row5_93
  · exact row5_94
  · exact row5_95
  · exact row5_96
theorem row4_38 : sieve roster 4 [(8,1,9),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,9}) (ds:=[0,1,2,4,8,9]) (mx:=9) (k:=7) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,2,10),(8,4,12),(8,8,16),(9,1,10),(9,2,11),(9,4,13),(9,8,17),(9,9,18)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_97
  · exact row5_98
  · exact row5_99
  · exact row5_100
  · exact row5_101
  · exact row5_102
  · exact row5_103
  · exact row5_104
theorem row4_39 : sieve roster 4 [(8,2,10),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10}) (ds:=[0,1,2,4,8,10]) (mx:=10) (k:=8) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,7),(8,1,9),(8,2,7),(8,2,9),(8,4,12),(8,8,16),(10,1,11),(10,2,12),(10,4,14),(10,8,18),(10,10,20)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_105
  · exact row5_106
  · exact row5_107
  · exact row5_108
  · exact row5_109
  · exact row5_110
  · exact row5_111
  · exact row5_112
  · exact row5_113
  · exact row5_114
  · exact row5_115
theorem row4_40 : sieve roster 4 [(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12}) (ds:=[0,1,2,4,8,12]) (mx:=12) (k:=9) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,2,6),(4,4,6),(4,4,7),(8,1,9),(8,2,10),(8,4,6),(8,4,7),(8,4,9),(8,4,10),(8,4,11),(8,8,16),(12,1,13),(12,2,14),(12,4,16),(12,8,20),(12,12,24)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_116
  · exact row5_117
  · exact row5_118
  · exact row5_119
  · exact row5_120
  · exact row5_121
  · exact row5_122
  · exact row5_123
  · exact row5_124
  · exact row5_125
  · exact row5_126
  · exact row5_127
  · exact row5_128
  · exact row5_129
  · exact row5_130
  · exact row5_131
theorem row4_41 : sieve roster 4 [(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,16}) (ds:=[0,1,2,4,8,16]) (mx:=16) (k:=10) (n:=4) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,1,5),(4,2,6),(4,4,5),(4,4,6),(4,4,7),(8,1,9),(8,2,10),(8,4,12),(8,8,5),(8,8,6),(8,8,7),(8,8,9),(8,8,10),(8,8,12),(16,1,17),(16,2,18),(16,4,20),(16,8,24),(16,16,32)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_132
  · exact row5_133
  · exact row5_134
  · exact row5_135
  · exact row5_136
  · exact row5_137
  · exact row5_138
  · exact row5_139
  · exact row5_140
  · exact row5_141
  · exact row5_142
  · exact row5_143
  · exact row5_144
  · exact row5_145
  · exact row5_146
  · exact row5_147
  · exact row5_148
  · exact row5_149
  · exact row5_150
theorem row3_0 : sieve roster 5 [(2,2,4),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4}) (ds:=[0,1,2,3,4]) (mx:=4) (k:=0) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,8)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row4_0
theorem row3_1 : sieve roster 5 [(3,1,4),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4}) (ds:=[0,1,2,3,4]) (mx:=4) (k:=0) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,4,8)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row4_1
theorem row3_2 : sieve roster 5 [(3,2,5),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,5}) (ds:=[0,1,2,3,5]) (mx:=5) (k:=1) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(5,2,7),(5,3,8),(5,5,10)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact row4_2
  · exact row4_3
  · exact row4_4
theorem row3_3 : sieve roster 5 [(3,3,6),(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,6}) (ds:=[0,1,2,3,6]) (mx:=6) (k:=2) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(3,2,5),(3,3,5),(6,1,7),(6,2,8),(6,3,9),(6,6,12)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4_5
  · exact row4_6
  · exact row4_7
  · exact row4_8
  · exact row4_9
  · exact row4_10
theorem row3_4 : sieve roster 5 [(2,1,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4}) (ds:=[0,1,2,3,4]) (mx:=4) (k:=1) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,3,7),(4,4,8)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact row4_11
  · exact row4_12
theorem row3_5 : sieve roster 5 [(2,2,3),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3,4}) (ds:=[0,1,2,3,4]) (mx:=4) (k:=1) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,3,7),(4,4,8)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact row4_13
  · exact row4_14
theorem row3_6 : sieve roster 5 [(4,1,5),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,5}) (ds:=[0,1,2,4,5]) (mx:=5) (k:=2) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(4,2,6),(4,4,8),(5,1,6),(5,2,7),(5,4,9),(5,5,10)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4_15
  · exact row4_16
  · exact row4_17
  · exact row4_18
  · exact row4_19
  · exact row4_20
theorem row3_7 : sieve roster 5 [(4,2,6),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,6}) (ds:=[0,1,2,4,6]) (mx:=6) (k:=3) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(2,1,3),(2,2,3),(4,1,5),(4,2,3),(4,2,5),(4,4,8),(6,1,7),(6,2,8),(6,4,10),(6,6,12)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4_21
  · exact row4_22
  · exact row4_23
  · exact row4_24
  · exact row4_25
  · exact row4_26
  · exact row4_27
  · exact row4_28
  · exact row4_29
  · exact row4_30
theorem row3_8 : sieve roster 5 [(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8}) (ds:=[0,1,2,4,8]) (mx:=8) (k:=4) (n:=3) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(2,1,3),(2,2,3),(4,1,5),(4,2,6),(4,4,3),(4,4,5),(4,4,6),(8,1,9),(8,2,10),(8,4,12),(8,8,16)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4_31
  · exact row4_32
  · exact row4_33
  · exact row4_34
  · exact row4_35
  · exact row4_36
  · exact row4_37
  · exact row4_38
  · exact row4_39
  · exact row4_40
  · exact row4_41
theorem row2_0 : sieve roster 6 [(2,1,3),(1,1,2)]=true := by
  apply quick (D:={0,1,2,3}) (ds:=[0,1,2,3]) (mx:=3) (k:=0) (n:=2) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(2,2,4),(3,1,4),(3,2,5),(3,3,6)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact row3_0
  · exact row3_1
  · exact row3_2
  · exact row3_3
theorem row2_1 : sieve roster 6 [(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4}) (ds:=[0,1,2,4]) (mx:=4) (k:=1) (n:=2) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(2,1,3),(2,2,3),(4,1,5),(4,2,6),(4,4,8)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact row3_4
  · exact row3_5
  · exact row3_6
  · exact row3_7
  · exact row3_8
theorem row1_0 : sieve roster 7 [(1,1,2)]=true := by
  apply quick (D:={0,1,2}) (ds:=[0,1,2]) (mx:=2) (k:=0) (n:=1) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(2,1,3),(2,2,4)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact row2_0
  · exact row2_1
theorem row0_0 : sieve roster 8 []=true := by
  apply quick (D:={0,1}) (ds:=[0,1]) (mx:=1) (k:=0) (n:=0) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(1,1,2)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact row1_0
#print axioms row0_0
open StructureCompetition.PencilSelection
open scoped Polynomial
/-- Original-program end point: an algebraically independent degree-56 output of an
eight-gate real program admits a history in the explicit finite roster. This conclusion
does not assert that every listed history can attain such an output. -/
theorem all_actual_generic_eight_programs {V:Reg} {p:ℝ[X]} (prog:Program initial 8 V)
    (hp:p∈V) (hd:p.natDegree=56)
    (hi:AlgebraicIndependent ℚ (fun j:Fin 57 => p.coeff j.val)) :
    ∃ w∈roster, GateHistory w V :=
  complete prog hp hd hi row0_0
#print axioms all_actual_generic_eight_programs
end MF25.ChapterSix.Table56
