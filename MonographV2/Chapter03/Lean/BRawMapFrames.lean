import BRowNaturalFull
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
variable (f : R →+* S)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def map2 (p:Two R) : Two S := (f p.1,f p.2)
def map3 (p:Three R) : Three S := (map2 f p.1,f p.2)
def map4 (p:Four R) : Four S := (map3 f p.1,f p.2)
def map5 (p:Five R) : Five S := (map4 f p.1,f p.2)
def map6 (p:Six R) : Six S := (map5 f p.1,f p.2)
def map7 (p:Seven R) : Seven S := (map6 f p.1,f p.2)

def mapOct (p:Oct R) : Oct S := ⟨f p.g,f p.d,f p.a,f p.b⟩
def mapDodec (p:Dodec R) : Dodec S := ⟨mapOct f p.old,map3 f p.x,map2 f p.y⟩
def mapTwenty (p:Twenty R) : Twenty S := ⟨mapDodec f p.old,map4 f p.x,map3 f p.y⟩
def mapFinal (p:Final R) : Final S := ⟨mapTwenty f p.old,map5 f p.x,map4 f p.y⟩
def mapData (p:Data R) : Data S := ⟨mapFinal f p.chain,f p.offset,map7 f p.weights⟩

lemma shift_map (h:R) (p:R[X]) : (shift h p).map f=shift (f h) (p.map f) := by
  simp [shift,Polynomial.map_sub,Polynomial.eval_map]

lemma first_map (c:R) : (first c).map f=first (f c) := by
  simp [first,smul_eq_C_mul]
lemma second_map (p:Two R) : (second p).map f=second (map2 f p) := by
  simp [second,join_apply,first_map,map2,smul_eq_C_mul]
lemma quartic_map (g:R) : (quartic g).map f=quartic (f g) := by simp [quartic]
lemma third_map (g:R) (p:Three R) : (third g p).map f=third (f g) (map3 f p) := by
  simp [third,join_apply,second_map,quartic_map,map3,smul_eq_C_mul]

lemma Oct.L_map (p:Oct R) : p.L.map f=(mapOct f p).L := by
  simp [Oct.L,mapOct,quartic_map,second_map,map2]
lemma Oct.R_map (p:Oct R) : p.R.map f=(mapOct f p).R := by
  simp [Oct.R,mapOct,quartic_map,second_map,map2]
lemma Oct.V_map (p:Oct R) : p.V.map f=(mapOct f p).V := by simp [Oct.V,Oct.L_map,Oct.R_map]
lemma Oct.frame_map (p:Oct R) (w:Four R) : (p.frame w).map f=(mapOct f p).frame (map4 f w) := by
  simp [Oct.frame,join_apply,third_map,Oct.V_map,map4,mapOct,smul_eq_C_mul]
lemma Dodec.L_map (p:Dodec R) : p.L.map f=(mapDodec f p).L := by
  simp [Dodec.L,mapDodec,Oct.V_map,third_map,mapOct]
lemma Dodec.R_map (p:Dodec R) : p.R.map f=(mapDodec f p).R := by
  simp [Dodec.R,mapDodec,quartic_map,second_map,mapOct]
lemma Dodec.V_map (p:Dodec R) : p.V.map f=(mapDodec f p).V := by simp [Dodec.V,Dodec.L_map,Dodec.R_map]
lemma Dodec.frame_map (p:Dodec R) (w:Five R) : (p.frame w).map f=(mapDodec f p).frame (map5 f w) := by
  simp [Dodec.frame,join_apply,Oct.frame_map,Dodec.V_map,map5,mapDodec,smul_eq_C_mul]
lemma Twenty.L_map (p:Twenty R) : p.L.map f=(mapTwenty f p).L := by
  simp [Twenty.L,mapTwenty,Dodec.V_map,Oct.frame_map,mapDodec]
lemma Twenty.R_map (p:Twenty R) : p.R.map f=(mapTwenty f p).R := by
  simp [Twenty.R,mapTwenty,Oct.V_map,third_map,mapDodec,mapOct]
lemma Twenty.V_map (p:Twenty R) : p.V.map f=(mapTwenty f p).V := by simp [Twenty.V,Twenty.L_map,Twenty.R_map]
lemma Twenty.frame_map (p:Twenty R) (w:Six R) : (p.frame w).map f=(mapTwenty f p).frame (map6 f w) := by
  simp [Twenty.frame,join_apply,Dodec.frame_map,Twenty.V_map,map6,mapTwenty,smul_eq_C_mul]
lemma Final.L_map (p:Final R) : p.L.map f=(mapFinal f p).L := by
  simp [Final.L,mapFinal,Twenty.V_map,Dodec.frame_map,mapTwenty]
lemma Final.R_map (p:Final R) : p.R.map f=(mapFinal f p).R := by
  simp [Final.R,mapFinal,Dodec.V_map,Oct.frame_map,mapTwenty,mapDodec]
lemma Final.V_map (p:Final R) : p.V.map f=(mapFinal f p).V := by simp [Final.V,Final.L_map,Final.R_map]
lemma Final.frame_map (p:Final R) (w:Seven R) : (p.frame w).map f=(mapFinal f p).frame (map7 f w) := by
  simp [Final.frame,join_apply,Twenty.frame_map,Final.V_map,map7,mapFinal,smul_eq_C_mul]
lemma Data.value_map (p:Data R) : p.value.map f=(mapData f p).value := by
  simp [Data.value,mapData,Final.frame_map]

lemma Oct.Move.map {h:R} {p q:Oct R} (m:Move h p q) : Move (f h) (mapOct f p) (mapOct f q) := by
  refine ⟨?_,?_,?_⟩
  · simp [mapOct,m.base,map_ofNat]
  · rw [←Oct.L_map,←Oct.L_map,←shift_map,m.left]
  · rw [←Oct.R_map,←Oct.R_map,←shift_map,m.right]
lemma Dodec.Move.map {h:R} {p q:Dodec R} (m:Move h p q) : Move (f h) (mapDodec f p) (mapDodec f q) := by
  refine ⟨m.prev.map f,?_,?_⟩
  · rw [←Dodec.L_map,←Dodec.L_map,←shift_map,m.left]
  · rw [←Dodec.R_map,←Dodec.R_map,←shift_map,m.right]
lemma Twenty.Move.map {h:R} {p q:Twenty R} (m:Move h p q) : Move (f h) (mapTwenty f p) (mapTwenty f q) := by
  refine ⟨m.prev.map f,?_,?_⟩
  · rw [←Twenty.L_map,←Twenty.L_map,←shift_map,m.left]
  · rw [←Twenty.R_map,←Twenty.R_map,←shift_map,m.right]
lemma Final.Move.map {h:R} {p q:Final R} (m:Move h p q) : Move (f h) (mapFinal f p) (mapFinal f q) := by
  refine ⟨m.prev.map f,?_,?_⟩
  · rw [←Final.L_map,←Final.L_map,←shift_map,m.left]
  · rw [←Final.R_map,←Final.R_map,←shift_map,m.right]
lemma Data.Move.map {h:R} {p q:Data R} (m:Move h p q) : Move (f h) (mapData f p) (mapData f q) := by
  refine ⟨m.chain.map f,?_⟩
  rw [←Data.value_map,←Data.value_map,←map_taylor,m.output]

variable [Nontrivial S]
theorem Data.slide_map (h:R) (p:Data R) : mapData f (Data.slide h p)=Data.slide (f h) (mapData f p) :=
  ((Data.moved h p).map f).unique (Data.moved _ _)

#print axioms Data.slide_map
end
end MultiplicationBudget.BRawRing
