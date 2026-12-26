import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch13

import BReflection.TenthGArchiveMap01

import BReflection.TenthGArchiveMap03

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a156 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a156 j) (chartVal x ∘ slot_a156)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys156_reflection_free_tenth_g_g021_orig=orig_a156 := by rfl
  have hall : (orig_a156).all (fun raw=>decide (unpackSPoly 8 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a156 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=8) MultiplicationBudget.BReflection.TransferCerts.sys156_reflection_free_tenth_g_g021_orig x
  · intro raw hr
    have hr' : raw∈orig_a156 := by simpa only [horig] using hr
    have he : unpackSPoly 8 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys156_reflection_free_tenth_g_g021_unit_ideal
#print axioms consume_a156

theorem reject_a156 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc7 : z 7=0) (hc6 : z 6=0) (hc4 : z 4=1) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a156 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 8, z 5, z 2 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a156=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a156,Function.comp_apply, hc0, hc7, hc6, hc4, hc9]
  exact consume_a156 x (by simpa only [he] using hz)
#print axioms reject_a156

theorem consume_a165 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a165 j) (chartVal x ∘ slot_a165)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys165_reflection_free_tenth_g_g400_orig=orig_a165 := by rfl
  have hall : (orig_a165).all (fun raw=>decide (unpackSPoly 12 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a165 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=12) MultiplicationBudget.BReflection.TransferCerts.sys165_reflection_free_tenth_g_g400_orig x
  · intro raw hr
    have hr' : raw∈orig_a165 := by simpa only [horig] using hr
    have he : unpackSPoly 12 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys165_reflection_free_tenth_g_g400_unit_ideal
#print axioms consume_a165

theorem reject_a165 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a165 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 3, z 5, z 7 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a165=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a165,Function.comp_apply, hc0, hc2, hc8, hc6, hc9]
  exact consume_a165 x (by simpa only [he] using hz)
#print axioms reject_a165

end
end MultiplicationBudget.BReflection.TenthG

