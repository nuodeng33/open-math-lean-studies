import BReflection.TenthGChart
import BReflection.NinthPackedChart
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
set_option maxHeartbeats 2000000
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal digitCheck packedRow packedRow_eval digitCheck_sound)
def cornerSlot : Fin 10→Fin (4+2) := ![1,0,5,1,0,3,0,4,2,0]
theorem corner_g030_four_zero {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K)
    (ha : z 0=1) (hd : z 1=0) (hr : z 3=1) (hx : z 4=0) (hu : z 6=0) (hz9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms ⟨true,false⟩ j) z=0) :
    z 2=0 ∧ z 5=0 ∧ z 7=0 ∧ z 8=0 := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![z 8,z 5,z 7,z 2] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ cornerSlot=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,cornerSlot,Function.comp_apply,ha,hd,hr,hx,hu,hz9]
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have eq (j : Fin 9) (h : digitCheck cornerSlot (chartTerms ⟨true,false⟩ j)=true) :
      evalSPoly 4 x (packedRow cornerSlot (chartTerms ⟨true,false⟩ j))=0 := by
    rw [packedRow_eval _ _ _ (digitCheck_sound _ _ h),he,hz j]
  have e0:=eq 0 (by decide +kernel)
  rw [show packedRow cornerSlot (chartTerms ⟨true,false⟩ 0)=[(32768,27)] by decide +kernel] at e0
  have e2:=eq 2 (by decide +kernel)
  rw [show packedRow cornerSlot (chartTerms ⟨true,false⟩ 2)=[(1,7),(32768,28)] by decide +kernel] at e2
  have e4:=eq 4 (by decide +kernel)
  rw [show packedRow cornerSlot (chartTerms ⟨true,false⟩ 4)=[(64,12),(1024,7)] by decide +kernel] at e4
  have e5:=eq 5 (by decide +kernel)
  rw [show packedRow cornerSlot (chartTerms ⟨true,false⟩ 5)=[(33,24),(64,10),(1024,17),(32768,4)] by decide +kernel] at e5
  norm_num [evalSPoly,evalMKey,x] at e0 e2 e4 e5
  have hh : z 2=0 := by
    apply e0.resolve_left
    intro h27
    have ho : (1:K)=0 := by linear_combination 23*h27-20*hp
    exact one_ne_zero ho
  have hs : z 8=0 := by
    rw [hh] at e2
    linear_combination 9*e2-2*(z 8)*hp
  rw [hh,hs] at e5
  have ht2 : (z 5)^2=0 := by linear_combination 3*(7*e5-17*e4)+13*(z 5)^2*hp
  have ht : z 5=0 := by by_contra h; exact pow_ne_zero 2 h ht2
  have hc : z 7=0 := by
    rw [ht] at e4
    linear_combination 9*e4-2*(z 7)*hp
  exact ⟨hh,ht,hc,hs⟩
#print axioms corner_g030_four_zero
end
end MultiplicationBudget.BReflection.TenthG
