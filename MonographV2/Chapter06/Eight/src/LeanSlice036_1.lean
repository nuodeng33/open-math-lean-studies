import QuickCut
import Deficit
import LeanSlice036_0
namespace MF25.ChapterSix.Table56
namespace GP130
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem T7_1898 : sieve roster 1 [(20,12,28),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,32}) (ds:=[0,1,2,4,8,12,20,28,32]) (mx:=32) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1902 : sieve roster 1 [(20,20,40),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1903 : sieve roster 1 [(32,4,36),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,36}) (ds:=[0,1,2,4,8,12,20,32,36]) (mx:=36) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1904 : sieve roster 1 [(32,8,40),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1905 : sieve roster 1 [(32,12,44),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,44}) (ds:=[0,1,2,4,8,12,20,32,44]) (mx:=44) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1906 : sieve roster 1 [(32,20,52),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,52}) (ds:=[0,1,2,4,8,12,20,32,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1907 : sieve roster 1 [(32,32,64),(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,64}) (ds:=[0,1,2,4,8,12,20,32,64]) (mx:=64) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1911 : sieve roster 1 [(12,8,16),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20,40}) (ds:=[0,1,2,4,8,12,16,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1912 : sieve roster 1 [(12,8,17),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,17,20,40}) (ds:=[0,1,2,4,8,12,17,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1913 : sieve roster 1 [(12,8,18),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,18,20,40}) (ds:=[0,1,2,4,8,12,18,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1914 : sieve roster 1 [(12,8,19),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,19,20,40}) (ds:=[0,1,2,4,8,12,19,20,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1915 : sieve roster 1 [(12,12,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1916 : sieve roster 1 [(20,4,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=33) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1917 : sieve roster 1 [(20,8,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1918 : sieve roster 1 [(20,12,32),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1927 : sieve roster 1 [(20,20,22),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,22,40}) (ds:=[0,1,2,4,8,12,20,22,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1928 : sieve roster 1 [(20,20,23),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,23,40}) (ds:=[0,1,2,4,8,12,20,23,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1929 : sieve roster 1 [(20,20,24),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24,40}) (ds:=[0,1,2,4,8,12,20,24,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1930 : sieve roster 1 [(20,20,28),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28,40}) (ds:=[0,1,2,4,8,12,20,28,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_557
theorem T7_1931 : sieve roster 1 [(20,20,32),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32,40}) (ds:=[0,1,2,4,8,12,20,32,40]) (mx:=40) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1933 : sieve roster 1 [(40,4,44),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,44}) (ds:=[0,1,2,4,8,12,20,40,44]) (mx:=44) (k:=34) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1934 : sieve roster 1 [(40,8,48),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,48}) (ds:=[0,1,2,4,8,12,20,40,48]) (mx:=48) (k:=35) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1935 : sieve roster 1 [(40,12,52),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,52}) (ds:=[0,1,2,4,8,12,20,40,52]) (mx:=52) (k:=36) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T7_1936 : sieve roster 1 [(40,20,60),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,60}) (ds:=[0,1,2,4,8,12,20,40,60]) (mx:=60) (k:=37) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(40,20,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact L8_558
theorem T7_1937 : sieve roster 1 [(40,40,80),(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40,80}) (ds:=[0,1,2,4,8,12,20,40,80]) (mx:=80) (k:=38) (n:=7) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [] (by decide +kernel)
  simp
theorem T6_524 : sieve roster 2 [(8,4,10),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,10,12,20}) (ds:=[0,1,2,4,8,10,12,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1827
theorem T6_525 : sieve roster 2 [(8,4,11),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,11,12,20}) (ds:=[0,1,2,4,8,11,12,20]) (mx:=20) (k:=21) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  subst t
  exact T7_1828
theorem T6_526 : sieve roster 2 [(8,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1829
  · exact T7_1830
theorem T6_528 : sieve roster 2 [(12,4,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1832
  · exact T7_1833
theorem T6_531 : sieve roster 2 [(12,8,13),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,13,20}) (ds:=[0,1,2,4,8,12,13,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,13,33),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact T7_1837
  · exact T7_1838
  · exact T7_1839
theorem T6_532 : sieve roster 2 [(12,8,14),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,14,20}) (ds:=[0,1,2,4,8,12,14,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(14,14,28),(20,12,32),(20,14,34),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1840
  · exact T7_1841
  · exact T7_1842
  · exact T7_1843
theorem T6_533 : sieve roster 2 [(12,8,15),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,15,20}) (ds:=[0,1,2,4,8,12,15,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(15,15,30),(20,12,32),(20,15,35),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1844
  · exact T7_1845
  · exact T7_1846
  · exact T7_1847
theorem T6_534 : sieve roster 2 [(12,8,16),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,16,20}) (ds:=[0,1,2,4,8,12,16,20]) (mx:=20) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(16,16,32),(20,12,32),(20,16,36),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1848
  · exact T7_1849
  · exact T7_1850
  · exact T7_1851
theorem T6_538 : sieve roster 2 [(12,12,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40),(24,8,32),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1864
  · exact T7_1865
  · exact T7_1866
  · exact T7_1867
  · exact T7_1868
  · exact T7_1869
theorem T6_540 : sieve roster 2 [(20,2,22),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,22}) (ds:=[0,1,2,4,8,12,20,22]) (mx:=22) (k:=22) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(22,20,42),(22,22,44)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact T7_1871
  · exact T7_1872
theorem T6_541 : sieve roster 2 [(20,4,24),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,24}) (ds:=[0,1,2,4,8,12,20,24]) (mx:=24) (k:=23) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,20,40),(24,12,36),(24,20,44),(24,24,48)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact T7_1873
  · exact T7_1874
  · exact T7_1875
  · exact T7_1876
theorem T6_542 : sieve roster 2 [(20,8,28),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,28}) (ds:=[0,1,2,4,8,12,20,28]) (mx:=28) (k:=24) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(20,12,32),(20,20,40),(28,8,36),(28,12,40),(28,20,48),(28,28,56)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1877
  · exact T7_1878
  · exact T7_1879
  · exact T7_1880
  · exact T7_1881
  · exact T7_1882
theorem T6_543 : sieve roster 2 [(20,12,32),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,32}) (ds:=[0,1,2,4,8,12,20,32]) (mx:=32) (k:=25) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,12,24),(20,8,28),(20,12,14),(20,12,15),(20,12,16),(20,12,17),(20,12,18),(20,12,19),(20,12,21),(20,12,22),(20,12,23),(20,12,24),(20,12,25),(20,12,26),(20,12,27),(20,12,28),(20,12,29),(20,12,30),(20,12,31),(20,20,40),(32,4,36),(32,8,40),(32,12,44),(32,20,52),(32,32,64)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1883
  · exact T7_1884
  · exact T7_1885
  · exact T7_1886
  · exact T7_1887
  · exact T7_1888
  · exact T7_1889
  · exact T7_1890
  · exact T7_1891
  · exact T7_1892
  · exact T7_1893
  · exact T7_1894
  · exact T7_1895
  · exact T7_1896
  · exact T7_1897
  · exact T7_1898
  · exact T7_1899
  · exact T7_1900
  · exact T7_1901
  · exact T7_1902
  · exact T7_1903
  · exact T7_1904
  · exact T7_1905
  · exact T7_1906
  · exact T7_1907
theorem T6_544 : sieve roster 2 [(20,20,40),(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20,40}) (ds:=[0,1,2,4,8,12,20,40]) (mx:=40) (k:=26) (n:=6) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(12,8,13),(12,8,14),(12,8,15),(12,8,16),(12,8,17),(12,8,18),(12,8,19),(12,12,24),(20,4,24),(20,8,28),(20,12,32),(20,20,13),(20,20,14),(20,20,15),(20,20,16),(20,20,17),(20,20,18),(20,20,19),(20,20,21),(20,20,22),(20,20,23),(20,20,24),(20,20,28),(20,20,32),(40,2,42),(40,4,44),(40,8,48),(40,12,52),(40,20,60),(40,40,80)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T7_1908
  · exact T7_1909
  · exact T7_1910
  · exact T7_1911
  · exact T7_1912
  · exact T7_1913
  · exact T7_1914
  · exact T7_1915
  · exact T7_1916
  · exact T7_1917
  · exact T7_1918
  · exact T7_1919
  · exact T7_1920
  · exact T7_1921
  · exact T7_1922
  · exact T7_1923
  · exact T7_1924
  · exact T7_1925
  · exact T7_1926
  · exact T7_1927
  · exact T7_1928
  · exact T7_1929
  · exact T7_1930
  · exact T7_1931
  · exact T7_1932
  · exact T7_1933
  · exact T7_1934
  · exact T7_1935
  · exact T7_1936
  · exact T7_1937
theorem T5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := by
  apply quick (D:={0,1,2,4,8,12,20}) (ds:=[0,1,2,4,8,12,20]) (mx:=20) (k:=16) (n:=5) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) [(8,4,10),(8,4,11),(8,8,16),(12,2,14),(12,4,16),(12,8,10),(12,8,11),(12,8,13),(12,8,14),(12,8,15),(12,8,16),(12,8,17),(12,8,18),(12,8,19),(12,12,24),(20,1,21),(20,2,22),(20,4,24),(20,8,28),(20,12,32),(20,20,40)] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T6_524
  · exact T6_525
  · exact T6_526
  · exact T6_527
  · exact T6_528
  · exact T6_529
  · exact T6_530
  · exact T6_531
  · exact T6_532
  · exact T6_533
  · exact T6_534
  · exact T6_535
  · exact T6_536
  · exact T6_537
  · exact T6_538
  · exact T6_539
  · exact T6_540
  · exact T6_541
  · exact T6_542
  · exact T6_543
  · exact T6_544
theorem row5_130 : sieve roster 3 [(12,8,20),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]=true := T5_130
end GP130
end MF25.ChapterSix.Table56
namespace MF25.ChapterSix.Table56
namespace GP145
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
theorem C0 : cash [(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 10 := (tab_basic _).trans (by decide +kernel)
theorem F0 : fee56 {0,1,2,4,8,16} 8 8 12 ≤ 5 := (cost_packed {0,1,2,4,8,16} 8 8 12 0 (by decide +kernel)).trans (by decide +kernel)
theorem C1 : cash [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 15 := tab_cons (D:={0,1,2,4,8,16}) (by decide +kernel) C0 F0
theorem F1 : fee56 {0,1,2,4,8,12,16} 8 4 10 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 4 10).trans (by decide +kernel)
theorem C2 : cash [(8,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F1
theorem T6_630 : sieve roster 2 [(8,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C2 _) _) (by decide +kernel))
theorem F2 : fee56 {0,1,2,4,8,12,16} 8 4 11 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 4 11).trans (by decide +kernel)
theorem C3 : cash [(8,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F2
theorem T6_631 : sieve roster 2 [(8,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C3 _) _) (by decide +kernel))
theorem F3 : fee56 {0,1,2,4,8,12,16} 8 8 10 ≤ 5 := (cost_basic {0,1,2,4,8,12,16} 8 8 10).trans (by decide +kernel)
theorem C4 : cash [(8,8,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F3
theorem T6_632 : sieve roster 2 [(8,8,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C4 _) _) (by decide +kernel))
theorem C5 : cash [(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 16 := (tab_basic _).trans (by decide +kernel)
theorem F4 : fee56 {0,1,2,4,8,12,16} 12 2 14 ≤ 4 := (cost_cut {0,1,2,4,8,12,16} 12 2 14 4 (by decide +kernel)).trans (by decide +kernel)
theorem C6 : cash [(12,2,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F4
theorem T6_637 : sieve roster 2 [(12,2,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C6 _) _) (by decide +kernel))
theorem F5 : fee56 {0,1,2,4,8,12,16} 12 4 10 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 10).trans (by decide +kernel)
theorem C7 : cash [(12,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F5
theorem T6_638 : sieve roster 2 [(12,4,10),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C7 _) _) (by decide +kernel))
theorem F6 : fee56 {0,1,2,4,8,12,16} 12 4 11 ≤ 4 := (cost_forced {0,1,2,4,8,12,16} 12 4 11).trans (by decide +kernel)
theorem C8 : cash [(12,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F6
theorem T6_639 : sieve roster 2 [(12,4,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C8 _) _) (by decide +kernel))
theorem F7 : fee56 {0,1,2,4,8,12,16} 12 4 13 ≤ 5 := (cost_forced {0,1,2,4,8,12,16} 12 4 13).trans (by decide +kernel)
theorem C9 : cash [(12,4,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F7
theorem T6_640 : sieve roster 2 [(12,4,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C9 _) _) (by decide +kernel))
theorem F8 : fee56 {0,1,2,4,8,12,16} 16 1 17 ≤ 4 := (cost_cut {0,1,2,4,8,12,16} 16 1 17 2 (by decide +kernel)).trans (by decide +kernel)
theorem C10 : cash [(16,1,17),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C5 F8
theorem T6_645 : sieve roster 2 [(16,1,17),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C10 _) _) (by decide +kernel))
theorem F9 : fee56 {0,1,2,4,8,12,16} 16 2 18 ≤ 5 := (cost_cut {0,1,2,4,8,12,16} 16 2 18 4 (by decide +kernel)).trans (by decide +kernel)
theorem C11 : cash [(16,2,18),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 20 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F9
theorem T6_646 : sieve roster 2 [(16,2,18),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C11 _) _) (by decide +kernel))
theorem F10 : fee56 {0,1,2,4,8,12,16} 8 8 11 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 11).trans (by decide +kernel)
theorem C12 : cash [(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F10
theorem F11 : fee56 {0,1,2,4,8,11,12,16} 16 12 28 ≤ 11 := (cost_basic {0,1,2,4,8,11,12,16} 16 12 28).trans (by decide +kernel)
theorem C13 : cash [(16,12,28),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,11,12,16}) (by decide +kernel) C12 F11
theorem T7_2322 : sieve roster 1 [(16,12,28),(8,8,11),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C13 _) _) (by decide +kernel))
theorem F12 : fee56 {0,1,2,4,8,12,16} 8 8 13 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 13).trans (by decide +kernel)
theorem C14 : cash [(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F12
theorem F13 : fee56 {0,1,2,4,8,12,13,16} 16 13 29 ≤ 11 := (cost_basic {0,1,2,4,8,12,13,16} 16 13 29).trans (by decide +kernel)
theorem C15 : cash [(16,13,29),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,13,16}) (by decide +kernel) C14 F13
theorem T7_2324 : sieve roster 1 [(16,13,29),(8,8,13),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C15 _) _) (by decide +kernel))
theorem F14 : fee56 {0,1,2,4,8,12,16} 8 8 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 14).trans (by decide +kernel)
theorem C16 : cash [(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F14
theorem F15 : fee56 {0,1,2,4,8,12,14,16} 16 14 30 ≤ 11 := (cost_basic {0,1,2,4,8,12,14,16} 16 14 30).trans (by decide +kernel)
theorem C17 : cash [(16,14,30),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,16}) (by decide +kernel) C16 F15
theorem T7_2326 : sieve roster 1 [(16,14,30),(8,8,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C17 _) _) (by decide +kernel))
theorem F16 : fee56 {0,1,2,4,8,12,16} 8 8 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 8 8 15).trans (by decide +kernel)
theorem C18 : cash [(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F16
theorem F17 : fee56 {0,1,2,4,8,12,15,16} 16 15 31 ≤ 11 := (cost_basic {0,1,2,4,8,12,15,16} 16 15 31).trans (by decide +kernel)
theorem C19 : cash [(16,15,31),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,16}) (by decide +kernel) C18 F17
theorem T7_2328 : sieve roster 1 [(16,15,31),(8,8,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C19 _) _) (by decide +kernel))
theorem F18 : fee56 {0,1,2,4,8,12,16} 12 4 14 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 14).trans (by decide +kernel)
theorem C20 : cash [(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F18
theorem C21 : cash [(16,14,30),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,14,16}) (by decide +kernel) C20 F15
theorem T7_2336 : sieve roster 1 [(16,14,30),(12,4,14),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C21 _) _) (by decide +kernel))
theorem F19 : fee56 {0,1,2,4,8,12,16} 12 4 15 ≤ 6 := (cost_basic {0,1,2,4,8,12,16} 12 4 15).trans (by decide +kernel)
theorem C22 : cash [(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 21 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F19
theorem C23 : cash [(16,15,31),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,15,16}) (by decide +kernel) C22 F17
theorem T7_2338 : sieve roster 1 [(16,15,31),(12,4,15),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C23 _) _) (by decide +kernel))
theorem F20 : fee56 {0,1,2,4,8,12,16} 12 8 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 12 8 20).trans (by decide +kernel)
theorem C24 : cash [(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F20
theorem F21 : fee56 {0,1,2,4,8,12,16,20} 16 16 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,20} 16 16 32).trans (by decide +kernel)
theorem C25 : cash [(16,16,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F21
theorem T7_2340 : sieve roster 1 [(16,16,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C25 _) _) (by decide +kernel))
theorem F22 : fee56 {0,1,2,4,8,12,16,20} 20 12 32 ≤ 10 := (cost_basic {0,1,2,4,8,12,16,20} 20 12 32).trans (by decide +kernel)
theorem C26 : cash [(20,12,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C24 F22
theorem T7_2341 : sieve roster 1 [(20,12,32),(12,8,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C26 _) _) (by decide +kernel))
theorem F23 : fee56 {0,1,2,4,8,12,16} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 12 12 24).trans (by decide +kernel)
theorem C27 : cash [(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F23
theorem F24 : fee56 {0,1,2,4,8,12,16,24} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 16 12 28).trans (by decide +kernel)
theorem C28 : cash [(16,12,28),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F24
theorem T7_2344 : sieve roster 1 [(16,12,28),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C28 _) _) (by decide +kernel))
theorem F25 : fee56 {0,1,2,4,8,12,16,24} 24 8 32 ≤ 9 := (cost_basic {0,1,2,4,8,12,16,24} 24 8 32).trans (by decide +kernel)
theorem C29 : cash [(24,8,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C27 F25
theorem T7_2346 : sieve roster 1 [(24,8,32),(12,12,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C29 _) _) (by decide +kernel))
theorem F26 : fee56 {0,1,2,4,8,12,16} 16 4 20 ≤ 7 := (cost_basic {0,1,2,4,8,12,16} 16 4 20).trans (by decide +kernel)
theorem C30 : cash [(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 22 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F26
theorem C31 : cash [(16,16,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F21
theorem T7_2353 : sieve roster 1 [(16,16,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C31 _) _) (by decide +kernel))
theorem C32 : cash [(20,12,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,20}) (by decide +kernel) C30 F22
theorem T7_2354 : sieve roster 1 [(20,12,32),(16,4,20),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C32 _) _) (by decide +kernel))
theorem F27 : fee56 {0,1,2,4,8,12,16} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16} 16 8 24).trans (by decide +kernel)
theorem C33 : cash [(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 23 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F27
theorem C34 : cash [(16,12,28),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F24
theorem T7_2357 : sieve roster 1 [(16,12,28),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C34 _) _) (by decide +kernel))
theorem C35 : cash [(24,8,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,24}) (by decide +kernel) C33 F25
theorem T7_2359 : sieve roster 1 [(24,8,32),(16,8,24),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C35 _) _) (by decide +kernel))
theorem F28 : fee56 {0,1,2,4,8,12,16} 16 12 28 ≤ 9 := (cost_basic {0,1,2,4,8,12,16} 16 12 28).trans (by decide +kernel)
theorem C36 : cash [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 24 := tab_cons (D:={0,1,2,4,8,12,16}) (by decide +kernel) C1 F28
theorem F29 : fee56 {0,1,2,4,8,12,16,28} 12 12 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 12 12 24).trans (by decide +kernel)
theorem C37 : cash [(12,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F29
theorem T7_2363 : sieve roster 1 [(12,12,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C37 _) _) (by decide +kernel))
theorem F30 : fee56 {0,1,2,4,8,12,16,28} 16 8 24 ≤ 8 := (cost_basic {0,1,2,4,8,12,16,28} 16 8 24).trans (by decide +kernel)
theorem C38 : cash [(16,8,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F30
theorem T7_2364 : sieve roster 1 [(16,8,24),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C38 _) _) (by decide +kernel))
theorem C39 : cash [(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 25 := (tab_basic _).trans (by decide +kernel)
theorem F31 : fee56 {0,1,2,4,8,12,16,28} 16 12 14 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 14).trans (by decide +kernel)
theorem C40 : cash [(16,12,14),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F31
theorem T7_2365 : sieve roster 1 [(16,12,14),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C40 _) _) (by decide +kernel))
theorem F32 : fee56 {0,1,2,4,8,12,16,28} 16 12 15 ≤ 5 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 15).trans (by decide +kernel)
theorem C41 : cash [(16,12,15),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 30 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F32
theorem T7_2366 : sieve roster 1 [(16,12,15),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C41 _) _) (by decide +kernel))
theorem F33 : fee56 {0,1,2,4,8,12,16,28} 16 12 17 ≤ 6 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 17).trans (by decide +kernel)
theorem C42 : cash [(16,12,17),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 31 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F33
theorem T7_2367 : sieve roster 1 [(16,12,17),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C42 _) _) (by decide +kernel))
theorem F34 : fee56 {0,1,2,4,8,12,16,28} 16 12 18 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 18).trans (by decide +kernel)
theorem C43 : cash [(16,12,18),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F34
theorem T7_2368 : sieve roster 1 [(16,12,18),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C43 _) _) (by decide +kernel))
theorem F35 : fee56 {0,1,2,4,8,12,16,28} 16 12 19 ≤ 7 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 19).trans (by decide +kernel)
theorem C44 : cash [(16,12,19),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C39 F35
theorem T7_2369 : sieve roster 1 [(16,12,19),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C44 _) _) (by decide +kernel))
theorem F36 : fee56 {0,1,2,4,8,12,16,28} 16 12 20 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 20).trans (by decide +kernel)
theorem C45 : cash [(16,12,20),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F36
theorem T7_2370 : sieve roster 1 [(16,12,20),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C45 _) _) (by decide +kernel))
theorem F37 : fee56 {0,1,2,4,8,12,16,28} 16 12 21 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 21).trans (by decide +kernel)
theorem C46 : cash [(16,12,21),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F37
theorem T7_2371 : sieve roster 1 [(16,12,21),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C46 _) _) (by decide +kernel))
theorem F38 : fee56 {0,1,2,4,8,12,16,28} 16 12 22 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 22).trans (by decide +kernel)
theorem C47 : cash [(16,12,22),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F38
theorem T7_2372 : sieve roster 1 [(16,12,22),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C47 _) _) (by decide +kernel))
theorem F39 : fee56 {0,1,2,4,8,12,16,28} 16 12 23 ≤ 8 := (cost_forced {0,1,2,4,8,12,16,28} 16 12 23).trans (by decide +kernel)
theorem C48 : cash [(16,12,23),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)] ≤ 32 := tab_cons (D:={0,1,2,4,8,12,16,28}) (by decide +kernel) C36 F39
theorem T7_2373 : sieve roster 1 [(16,12,23),(16,12,28),(8,8,12),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]=true := deficit roster (by decide +kernel) (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right C48 _) _) (by decide +kernel))
end GP145
end MF25.ChapterSix.Table56
