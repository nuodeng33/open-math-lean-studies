import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch11

import BReflection.TenthGArchiveMap02

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a163 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a163 j) (chartVal x ∘ slot_a163)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys163_reflection_free_tenth_g_g050_orig=orig_a163 := by rfl
  have hall : (orig_a163).all (fun raw=>decide (unpackSPoly 135 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a163 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=135) MultiplicationBudget.BReflection.TransferCerts.sys163_reflection_free_tenth_g_g050_orig x
  · intro raw hr
    have hr' : raw∈orig_a163 := by simpa only [horig] using hr
    have he : unpackSPoly 135 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys163_reflection_free_tenth_g_g050_unit_ideal
#print axioms consume_a163

theorem reject_a163 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc5 : z 5=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a163 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 4, z 3, z 8, z 7, z 2 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a163=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a163,Function.comp_apply, hc0, hc5, hc6, hc9]
  exact consume_a163 x (by simpa only [he] using hz)
#print axioms reject_a163

end
end MultiplicationBudget.BReflection.TenthG

