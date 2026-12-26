import QuarterRankHead
namespace MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {E:Type} [Field E] [CharZero E]

def oddScale (t:E) (z:Source E):Source E:=fun i=>if i.val<21 then z i else t*z i
omit [CharZero E] in
lemma fixedOut_oddScale (t:E) (z:Source E) : fixedOut (oddScale t z)=fixedOut z := by
  exact fixedOut_congr _ _ (fun i hi=>by simp [oddScale,hi])

omit [CharZero E] in
lemma mRow_oddScale (t:E) (z:Source E) (j:Fin 8) :
    mRow (oddScale t z) j.val=t*mRow z j.val := by
  fin_cases j <;> simp [oddScale,mRow] <;> ring

omit [CharZero E] in
lemma hRow_oddScale (t:E) (z:Source E) (j:Fin 7) :
    hRow (oddScale t z) j.val=t*hRow z j.val := by
  fin_cases j <;> simp [oddScale,hRow] <;> ring

omit [CharZero E] in
lemma zeroRows_oddScale (t:E) (z:Source E) (hz:ZeroRows z) : ZeroRows (oddScale t z) := by
  constructor
  · intro j;rw [mRow_oddScale,hz.1 j,mul_zero]
  · intro j;rw [hRow_oddScale,hz.2 j,mul_zero]

lemma free_odd_zero (z:Source E) (hz:ZeroRows z) (hm:z 23=0) (hn:z 24=0) (hf:z 25=0) :
    ∀ j:Fin 31,21≤j.val→z j=0 := by
  have h21:z 21=0 := by rw [head_eq21 z hz];simp [head21,hm]
  have h22:z 22=0 := by rw [head_eq22 z hz];simp [head22,hm,hn]
  have h26:z 26=0 := by rw [head_eq26 z hz];simp [head26,hm,hn,hf]
  have h27:z 27=0 := by rw [head_eq27 z hz];simp [head27,hm,hn,hf]
  have h28:z 28=0 := by rw [head_eq28 z hz];simp [head28,hm,hn,hf]
  have h29:z 29=0 := by rw [head_eq29 z hz];simp [head29,hm]
  have h30:z 30=0 := by rw [head_eq30 z hz];simp [head30,hm,hn]
  intro j hj
  fin_cases j <;> first | contradiction | assumption

omit [CharZero E] in
lemma zeroRows_of_oddOut (z:Source E) (h:oddOut z=0) : ZeroRows z := by
  constructor
  · intro j
    have H:=congrFun h (⟨2*j.val,by omega⟩:Fin 15)
    rw [odd_second_coeff] at H
    rw [actual_M,m_coeff] at H
    exact H
  · intro j
    have H:=congrFun h (⟨2*j.val+1,by omega⟩:Fin 15)
    rw [odd_mixed_coeff] at H
    rw [actual_H,h_coeff] at H
    exact H

#print axioms zeroRows_oddScale
#print axioms free_odd_zero
#print axioms zeroRows_of_oddOut
end
end MultiplicationBudget.BReflection.QuarterRank
