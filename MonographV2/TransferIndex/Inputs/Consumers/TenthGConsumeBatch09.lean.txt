import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch09

import BReflection.TenthGArchiveMap02

import BReflection.TenthGArchiveMap03

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a164 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a164 j) (chartVal x ∘ slot_a164)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys164_reflection_free_tenth_g_g051_orig=orig_a164 := by rfl
  have hall : (orig_a164).all (fun raw=>decide (unpackSPoly 8 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a164 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=8) MultiplicationBudget.BReflection.TransferCerts.sys164_reflection_free_tenth_g_g051_orig x
  · intro raw hr
    have hr' : raw∈orig_a164 := by simpa only [horig] using hr
    have he : unpackSPoly 8 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys164_reflection_free_tenth_g_g051_unit_ideal
#print axioms consume_a164

theorem reject_a164 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc7 : z 7=0) (hc5 : z 5=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a164 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 3, z 8, z 2 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a164=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a164,Function.comp_apply, hc0, hc7, hc5, hc6, hc9]
  exact consume_a164 x (by simpa only [he] using hz)
#print axioms reject_a164

theorem consume_a166 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a166 j) (chartVal x ∘ slot_a166)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys166_reflection_free_tenth_g_g410_orig=orig_a166 := by rfl
  have hall : (orig_a166).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a166 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys166_reflection_free_tenth_g_g410_orig x
  · intro raw hr
    have hr' : raw∈orig_a166 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys166_reflection_free_tenth_g_g410_unit_ideal
#print axioms consume_a166

theorem reject_a166 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc1 : z 1=1) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a166 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 4, z 3, z 5, z 7 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a166=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a166,Function.comp_apply, hc0, hc1, hc2, hc8, hc6, hc9]
  exact consume_a166 x (by simpa only [he] using hz)
#print axioms reject_a166

theorem consume_a176 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a176 j) (chartVal x ∘ slot_a176)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys176_reflection_free_tenth_g_g751_orig=orig_a176 := by rfl
  have hall : (orig_a176).all (fun raw=>decide (unpackSPoly 5 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a176 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=5) MultiplicationBudget.BReflection.TransferCerts.sys176_reflection_free_tenth_g_g751_orig x
  · intro raw hr
    have hr' : raw∈orig_a176 := by simpa only [horig] using hr
    have he : unpackSPoly 5 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys176_reflection_free_tenth_g_g751_unit_ideal
#print axioms consume_a176

theorem reject_a176 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=1) (hc5 : z 5=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a176 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 4, z 3, z 8 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a176=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a176,Function.comp_apply, hc0, hc7, hc2, hc5, hc6, hc9]
  exact consume_a176 x (by simpa only [he] using hz)
#print axioms reject_a176

end
end MultiplicationBudget.BReflection.TenthG

