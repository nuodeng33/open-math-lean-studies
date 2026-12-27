import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch10

import BReflection.NinthArchiveMap02

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap04

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a110 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a110 j) (chartVal x ∘ slot_a110)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys110_reflection_free_ninth_f01_orig=orig_a110 := by rfl
  have hall : (orig_a110).all (fun raw=>decide (unpackSPoly 12 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a110 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=12) MultiplicationBudget.BReflection.TransferCerts.sys110_reflection_free_ninth_f01_orig x
  · intro raw hr
    have hr' : raw∈orig_a110 := by simpa only [horig] using hr
    have he : unpackSPoly 12 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys110_reflection_free_ninth_f01_unit_ideal
#print axioms consume_a110

theorem reject_a110 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a110 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 3, z 4, z 5, z 6, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a110=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a110,Function.comp_apply, hc7, hc2, hc0]
  exact consume_a110 x (by simpa only [he] using hz)
#print axioms reject_a110

theorem consume_a115 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a115 j) (chartVal x ∘ slot_a115)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys115_reflection_free_ninth_rf00c_orig=orig_a115 := by rfl
  have hall : (orig_a115).all (fun raw=>decide (unpackSPoly 43 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a115 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=43) MultiplicationBudget.BReflection.TransferCerts.sys115_reflection_free_ninth_rf00c_orig x
  · intro raw hr
    have hr' : raw∈orig_a115 := by simpa only [horig] using hr
    have he : unpackSPoly 43 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys115_reflection_free_ninth_rf00c_unit_ideal
#print axioms consume_a115

theorem reject_a115 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 7≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a115 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 7)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a115=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a115,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 5=1 := by
    change (z 7)⁻¹*z 7=1
    exact inv_mul_cancel₀ hn
  exact consume_a115 x hi (by simpa only [he] using hz)
#print axioms reject_a115

theorem consume_a140 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a140 j) (chartVal x ∘ slot_a140)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys140_reflection_free_ninth_vs00u_orig=orig_a140 := by rfl
  have hall : (orig_a140).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a140 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys140_reflection_free_ninth_vs00u_orig x
  · intro raw hr
    have hr' : raw∈orig_a140 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys140_reflection_free_ninth_vs00u_unit_ideal
#print axioms consume_a140

theorem reject_a140 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 6≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a140 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 6)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a140=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a140,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 3=1 := by
    change (z 6)⁻¹*z 6=1
    exact inv_mul_cancel₀ hn
  exact consume_a140 x hi (by simpa only [he] using hz)
#print axioms reject_a140

theorem consume_a142 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a142 j) (chartVal x ∘ slot_a142)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys142_reflection_free_ninth_xf00_orig=orig_a142 := by rfl
  have hall : (orig_a142).all (fun raw=>decide (unpackSPoly 33 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a142 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=33) MultiplicationBudget.BReflection.TransferCerts.sys142_reflection_free_ninth_xf00_orig x
  · intro raw hr
    have hr' : raw∈orig_a142 := by simpa only [horig] using hr
    have he : unpackSPoly 33 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys142_reflection_free_ninth_xf00_unit_ideal
#print axioms consume_a142

theorem reject_a142 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a142 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 3, z 5, z 6, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a142=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a142,Function.comp_apply, hc2, hc0, hc4]
  exact consume_a142 x (by simpa only [he] using hz)
#print axioms reject_a142

end
end MultiplicationBudget.BReflection.Ninth

