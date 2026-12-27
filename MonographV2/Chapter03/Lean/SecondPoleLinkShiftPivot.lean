import SecondPoleLinkShiftTerminal

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

/-- A triangular coordinate change adapted to the two high linear
forms and the third form -120a+nℓ. -/
def dispPivot (z : Fin 31→E) (i : Fin 31) :=
  if i=19 then z 27*dispA0 z+120*dispB0 z
  else if i=21 then dispA0 z
  else if i=23 then z 27*dispA1 z+120*dispB1 z
  else if i=25 then dispA1 z
  else z i

theorem disp_pivot_labels (z : Fin 31→E) (hz : AlgebraicIndependent ℚ z)
    (ho : Odd (Module.finrank ↥(generated z) E)) :
    AlgebraicIndependent ℚ (dispPivot z) ∧
       Odd (Module.finrank ↥(generated (dispPivot z)) E) := by
  let w := dispPivot z
  let K := generated w
  let φ := K.val
  let v := inside w
  have hm (i : Fin 31) : w i∈K := (v i).property
  have ha : dispA0 z∈K := hm 21
  have hb : dispA1 z∈K := hm 25
  have hn : z 27∈K := hm 27
  have aux (a b : E) (h : a∈K) (h' : z 27*a+120*b∈K) : b∈K := by
    have h'' := K.div_mem (K.sub_mem h' (K.mul_mem hn h)) (show (120:E)∈K from natCast_mem K 120)
    rwa [add_sub_cancel_left,show 120*b/120=b by ring] at h''
  have hc := aux (dispA0 z) (dispB0 z) ha (hm 19)
  have hd := aux (dispA1 z) (dispB1 z) hb (hm 23)
  have e17 : φ (v 17)=z 17 := rfl
  have e24 : φ (v 24)=z 24 := rfl
  have e26 : φ (v 26)=z 26 := rfl
  have e27 : φ (v 27)=z 27 := rfl
  have e28 : φ (v 28)=z 28 := rfl
  have e30 : φ (v 30)=z 30 := rfl
  have h25 : z 25∈K := by
    let t : K := -24*v 28+120*v 17-(⟨dispA1 z,hb⟩ : K)
    have ht : φ t=z 25 := by
      have h : φ (⟨dispA1 z,hb⟩ : K)=dispA1 z := rfl
      simp only [t,map_sub,map_add,map_mul,map_neg,map_ofNat,e28,e17,h]
      unfold dispA1
      ring
    rw [←ht]
    exact t.property
  let m : K := ⟨z 25,h25⟩
  have em : φ m=z 25 := rfl
  have h21 : z 21∈K := by
    let t : K := (⟨dispA0 z,ha⟩ : K)-16*v 28*v 28+16*v 24+48*v 28*v 17+
      2*m*v 17-120*v 17*v 17
    have ht : φ t=z 21 := by
      have h : φ (⟨dispA0 z,ha⟩ : K)=dispA0 z := rfl
      simp only [t,map_sub,map_add,map_mul,map_ofNat,e28,e17,e24,em,h]
      unfold dispA0
      ring
    rw [←ht]
    exact t.property
  have h23 : z 23∈K := by
    let t : K := 2*((⟨dispB1 z,hd⟩ : K)-7*v 30*v 28+3/8*v 30*m+8*v 26+v 27*v 17)
    have ht : φ t=z 23 := by
      have h : φ (⟨dispB1 z,hd⟩ : K)=dispB1 z := rfl
      simp only [t,map_sub,map_add,map_mul,map_ofNat,map_div₀,e28,e17,e26,e27,e30,em,h]
      unfold dispB1
      ring
    rw [←ht]
    exact t.property
  have h19 : z 19∈K := by
    let a : Fin 31→K := fun i =>
      if i=21 then ⟨z 21,h21⟩ else if i=23 then ⟨z 23,h23⟩ else if i=25 then m
      else if i=19 then 0 else v i
    have a17 : φ (a 17)=z 17 := rfl
    have a21 : φ (a 21)=z 21 := rfl
    have a22 : φ (a 22)=z 22 := rfl
    have a23 : φ (a 23)=z 23 := rfl
    have a24 : φ (a 24)=z 24 := rfl
    have a25 : φ (a 25)=z 25 := rfl
    have a26 : φ (a 26)=z 26 := rfl
    have a27 : φ (a 27)=z 27 := rfl
    have a28 : φ (a 28)=z 28 := rfl
    have a30 : φ (a 30)=z 30 := rfl
    have a19 : φ (a 19)=0 := map_zero φ
    have he : dispB0 z-φ (dispB0 a)=z 19 := by
      simp only [dispB0,map_add,map_mul,map_neg,map_one,map_ofNat,map_div₀,
        a17,a19,a21,a22,a23,a24,a25,a26,a27,a28,a30]
      ring
    rw [←he]
    exact K.sub_mem hc (dispB0 a).property
  refine shift_rank_transfer z w hz ho ?_
  intro i
  by_cases p : i=19
  · rwa [p]
  by_cases q : i=21
  · rwa [q]
  by_cases r : i=23
  · rwa [r]
  by_cases s : i=25
  · rwa [s]
  simpa only [w,dispPivot,ite_eq_right p,ite_eq_right q,ite_eq_right r,ite_eq_right s] using hm i

#print axioms dispPivot
#print axioms disp_pivot_labels
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
