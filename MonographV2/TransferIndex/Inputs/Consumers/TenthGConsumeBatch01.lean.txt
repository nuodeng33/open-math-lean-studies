import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch01

import BReflection.TenthGArchiveMap02

import BReflection.TenthGArchiveMap03

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a167 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a167 j) (chartVal x ∘ slot_a167)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys167_reflection_free_tenth_g_g450_orig=orig_a167 := by rfl
  have hall : (orig_a167).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a167 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys167_reflection_free_tenth_g_g450_orig x
  · intro raw hr
    have hr' : raw∈orig_a167 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys167_reflection_free_tenth_g_g450_unit_ideal
#print axioms consume_a167

theorem reject_a167 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc5 : z 5=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a167 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 4, z 3, z 7 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a167=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a167,Function.comp_apply, hc0, hc2, hc8, hc5, hc6, hc9]
  exact consume_a167 x (by simpa only [he] using hz)
#print axioms reject_a167

theorem consume_a170 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a170 j) (chartVal x ∘ slot_a170)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys170_reflection_free_tenth_g_g710_orig=orig_a170 := by rfl
  have hall : (orig_a170).all (fun raw=>decide (unpackSPoly 22 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a170 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=22) MultiplicationBudget.BReflection.TransferCerts.sys170_reflection_free_tenth_g_g710_orig x
  · intro raw hr
    have hr' : raw∈orig_a170 := by simpa only [horig] using hr
    have he : unpackSPoly 22 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys170_reflection_free_tenth_g_g710_unit_ideal
#print axioms consume_a170

theorem reject_a170 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc1 : z 1=1) (hc2 : z 2=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a170 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 4, z 3, z 8, z 5, z 7 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a170=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a170,Function.comp_apply, hc0, hc1, hc2, hc6, hc9]
  exact consume_a170 x (by simpa only [he] using hz)
#print axioms reject_a170

theorem consume_a174 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a174 j) (chartVal x ∘ slot_a174)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys174_reflection_free_tenth_g_g730_orig=orig_a174 := by rfl
  have hall : (orig_a174).all (fun raw=>decide (unpackSPoly 12 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a174 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=12) MultiplicationBudget.BReflection.TransferCerts.sys174_reflection_free_tenth_g_g730_orig x
  · intro raw hr
    have hr' : raw∈orig_a174 := by simpa only [horig] using hr
    have he : unpackSPoly 12 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys174_reflection_free_tenth_g_g730_unit_ideal
#print axioms consume_a174

theorem reject_a174 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=1) (hc3 : z 3=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a174 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 8, z 5, z 7 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a174=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a174,Function.comp_apply, hc0, hc2, hc3, hc6, hc9]
  exact consume_a174 x (by simpa only [he] using hz)
#print axioms reject_a174

end
end MultiplicationBudget.BReflection.TenthG

