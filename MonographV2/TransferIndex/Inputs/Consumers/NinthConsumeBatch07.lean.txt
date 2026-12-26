import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch07

import BReflection.NinthArchiveMap02

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a131 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a131 j) (chartVal x ∘ slot_a131)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys131_reflection_free_ninth_th11_orig=orig_a131 := by rfl
  have hall : (orig_a131).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a131 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys131_reflection_free_ninth_th11_orig x
  · intro raw hr
    have hr' : raw∈orig_a131 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys131_reflection_free_ninth_th11_unit_ideal
#print axioms consume_a131

theorem reject_a131 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a131 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 2, z 3, z 4, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a131=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a131,Function.comp_apply, hc7, hc0, hc5, hc6]
  exact consume_a131 x (by simpa only [he] using hz)
#print axioms reject_a131

end
end MultiplicationBudget.BReflection.Ninth

