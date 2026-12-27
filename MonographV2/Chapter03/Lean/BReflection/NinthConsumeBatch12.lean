import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch12

import BReflection.NinthArchiveMap01

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a101 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a101 j) (chartVal x ∘ slot_a101)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys101_reflection_free_ninth_df00_orig=orig_a101 := by rfl
  have hall : (orig_a101).all (fun raw=>decide (unpackSPoly 19 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a101 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=19) MultiplicationBudget.BReflection.TransferCerts.sys101_reflection_free_ninth_df00_orig x
  · intro raw hr
    have hr' : raw∈orig_a101 := by simpa only [horig] using hr
    have he : unpackSPoly 19 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys101_reflection_free_ninth_df00_unit_ideal
#print axioms consume_a101

theorem reject_a101 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc1 : z 1=1) (hc2 : z 2=1) (hc0 : z 0=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a101 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 3, z 4, z 5, z 6, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a101=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a101,Function.comp_apply, hc1, hc2, hc0]
  exact consume_a101 x (by simpa only [he] using hz)
#print axioms reject_a101

theorem consume_a113 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a113 j) (chartVal x ∘ slot_a113)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys113_reflection_free_ninth_h10_orig=orig_a113 := by rfl
  have hall : (orig_a113).all (fun raw=>decide (unpackSPoly 62 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a113 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=62) MultiplicationBudget.BReflection.TransferCerts.sys113_reflection_free_ninth_h10_orig x
  · intro raw hr
    have hr' : raw∈orig_a113 := by simpa only [horig] using hr
    have he : unpackSPoly 62 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys113_reflection_free_ninth_h10_unit_ideal
#print axioms consume_a113

theorem reject_a113 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a113 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 2, z 3, z 4, z 5, z 7, z 8, z 9 ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a113=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a113,Function.comp_apply, hc0, hc6]
  exact consume_a113 x (by simpa only [he] using hz)
#print axioms reject_a113

theorem consume_a138 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a138 j) (chartVal x ∘ slot_a138)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys138_reflection_free_ninth_vs00r_orig=orig_a138 := by rfl
  have hall : (orig_a138).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a138 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys138_reflection_free_ninth_vs00r_orig x
  · intro raw hr
    have hr' : raw∈orig_a138 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys138_reflection_free_ninth_vs00r_unit_ideal
#print axioms consume_a138

theorem reject_a138 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 9≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a138 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 9)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a138=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a138,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 5=1 := by
    change (z 9)⁻¹*z 9=1
    exact inv_mul_cancel₀ hn
  exact consume_a138 x hi (by simpa only [he] using hz)
#print axioms reject_a138

theorem consume_a148 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 5 * x 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a148 j) (chartVal x ∘ slot_a148)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys148_reflection_free_ninth_xs10r_orig=orig_a148 := by rfl
  have hall : (orig_a148).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a148 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys148_reflection_free_ninth_xs10r_orig x
  · intro raw hr
    have hr' : raw∈orig_a148 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys148_reflection_free_ninth_xs10r_unit_ideal
#print axioms consume_a148

theorem reject_a148 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hn : z 9≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a148 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 9, (z 9)⁻¹ ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a148=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a148,Function.comp_apply, hc2, hc0, hc8, hc6, hc4]
  have hi : x 5*x 4=1 := by
    change (z 9)⁻¹*z 9=1
    exact inv_mul_cancel₀ hn
  exact consume_a148 x hi (by simpa only [he] using hz)
#print axioms reject_a148

end
end MultiplicationBudget.BReflection.Ninth

