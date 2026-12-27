import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch09

import BReflection.NinthArchiveMap02

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a126 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a126 j) (chartVal x ∘ slot_a126)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys126_reflection_free_ninth_tf00_orig=orig_a126 := by rfl
  have hall : (orig_a126).all (fun raw=>decide (unpackSPoly 55 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a126 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=55) MultiplicationBudget.BReflection.TransferCerts.sys126_reflection_free_ninth_tf00_orig x
  · intro raw hr
    have hr' : raw∈orig_a126 := by simpa only [horig] using hr
    have he : unpackSPoly 55 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys126_reflection_free_ninth_tf00_unit_ideal
#print axioms consume_a126

theorem reject_a126 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc5 : z 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a126 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 3, z 4, z 6, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a126=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a126,Function.comp_apply, hc2, hc0, hc5]
  exact consume_a126 x (by simpa only [he] using hz)
#print axioms reject_a126

theorem consume_a135 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a135 j) (chartVal x ∘ slot_a135)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys135_reflection_free_ninth_vh01_orig=orig_a135 := by rfl
  have hall : (orig_a135).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a135 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys135_reflection_free_ninth_vh01_orig x
  · intro raw hr
    have hr' : raw∈orig_a135 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys135_reflection_free_ninth_vh01_unit_ideal
#print axioms consume_a135

theorem reject_a135 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a135 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 4, z 5, z 6, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a135=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a135,Function.comp_apply, hc7, hc0, hc3]
  exact consume_a135 x (by simpa only [he] using hz)
#print axioms reject_a135

theorem consume_a139 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 2=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a139 j) (chartVal x ∘ slot_a139)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys139_reflection_free_ninth_vs00t_orig=orig_a139 := by rfl
  have hall : (orig_a139).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a139 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys139_reflection_free_ninth_vs00t_orig x
  · intro raw hr
    have hr' : raw∈orig_a139 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys139_reflection_free_ninth_vs00t_unit_ideal
#print axioms consume_a139

theorem reject_a139 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 5≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a139 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 5)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a139=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a139,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 2=1 := by
    change (z 5)⁻¹*z 5=1
    exact inv_mul_cancel₀ hn
  exact consume_a139 x hi (by simpa only [he] using hz)
#print axioms reject_a139

end
end MultiplicationBudget.BReflection.Ninth

