import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch01

import BReflection.NinthArchiveMap02

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a120 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 1=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a120 j) (chartVal x ∘ slot_a120)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys120_reflection_free_ninth_rf00v_orig=orig_a120 := by rfl
  have hall : (orig_a120).all (fun raw=>decide (unpackSPoly 19 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a120 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=19) MultiplicationBudget.BReflection.TransferCerts.sys120_reflection_free_ninth_rf00v_orig x
  · intro raw hr
    have hr' : raw∈orig_a120 := by simpa only [horig] using hr
    have he : unpackSPoly 19 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys120_reflection_free_ninth_rf00v_unit_ideal
#print axioms consume_a120

theorem reject_a120 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 3≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a120 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 3)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a120=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a120,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 1=1 := by
    change (z 3)⁻¹*z 3=1
    exact inv_mul_cancel₀ hn
  exact consume_a120 x hi (by simpa only [he] using hz)
#print axioms reject_a120

theorem consume_a130 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a130 j) (chartVal x ∘ slot_a130)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys130_reflection_free_ninth_th10_orig=orig_a130 := by rfl
  have hall : (orig_a130).all (fun raw=>decide (unpackSPoly 37 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a130 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=37) MultiplicationBudget.BReflection.TransferCerts.sys130_reflection_free_ninth_th10_orig x
  · intro raw hr
    have hr' : raw∈orig_a130 := by simpa only [horig] using hr
    have he : unpackSPoly 37 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys130_reflection_free_ninth_th10_unit_ideal
#print axioms consume_a130

theorem reject_a130 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a130 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 4, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a130=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a130,Function.comp_apply, hc0, hc5, hc6]
  exact consume_a130 x (by simpa only [he] using hz)
#print axioms reject_a130

theorem consume_a137 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a137 j) (chartVal x ∘ slot_a137)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys137_reflection_free_ninth_vs00d_orig=orig_a137 := by rfl
  have hall : (orig_a137).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a137 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys137_reflection_free_ninth_vs00d_orig x
  · intro raw hr
    have hr' : raw∈orig_a137 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys137_reflection_free_ninth_vs00d_unit_ideal
#print axioms consume_a137

theorem reject_a137 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 1≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a137 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 1)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a137=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a137,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 0=1 := by
    change (z 1)⁻¹*z 1=1
    exact inv_mul_cancel₀ hn
  exact consume_a137 x hi (by simpa only [he] using hz)
#print axioms reject_a137

theorem consume_a143 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a143 j) (chartVal x ∘ slot_a143)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys143_reflection_free_ninth_xf01_orig=orig_a143 := by rfl
  have hall : (orig_a143).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a143 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys143_reflection_free_ninth_xf01_orig x
  · intro raw hr
    have hr' : raw∈orig_a143 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys143_reflection_free_ninth_xf01_unit_ideal
#print axioms consume_a143

theorem reject_a143 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a143 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 6, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a143=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a143,Function.comp_apply, hc7, hc2, hc0, hc4]
  exact consume_a143 x (by simpa only [he] using hz)
#print axioms reject_a143

end
end MultiplicationBudget.BReflection.Ninth

