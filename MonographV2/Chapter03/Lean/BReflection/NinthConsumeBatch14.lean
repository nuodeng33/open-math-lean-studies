import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch14

import BReflection.NinthArchiveMap02

import BReflection.NinthArchiveMap04

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a108 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a108 j) (chartVal x ∘ slot_a108)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys108_reflection_free_ninth_ds10_orig=orig_a108 := by rfl
  have hall : (orig_a108).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a108 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys108_reflection_free_ninth_ds10_orig x
  · intro raw hr
    have hr' : raw∈orig_a108 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys108_reflection_free_ninth_ds10_unit_ideal
#print axioms consume_a108

theorem reject_a108 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc1 : z 1=1) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a108 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 3, z 4, z 5, z 7, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a108=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a108,Function.comp_apply, hc1, hc2, hc0, hc8, hc6]
  exact consume_a108 x (by simpa only [he] using hz)
#print axioms reject_a108

theorem consume_a123 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a123 j) (chartVal x ∘ slot_a123)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys123_reflection_free_ninth_rh10_orig=orig_a123 := by rfl
  have hall : (orig_a123).all (fun raw=>decide (unpackSPoly 37 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a123 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=37) MultiplicationBudget.BReflection.TransferCerts.sys123_reflection_free_ninth_rh10_orig x
  · intro raw hr
    have hr' : raw∈orig_a123 := by simpa only [horig] using hr
    have he : unpackSPoly 37 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys123_reflection_free_ninth_rh10_unit_ideal
#print axioms consume_a123

theorem reject_a123 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc9 : z 9=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a123 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 4, z 5, z 7, z 8 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a123=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a123,Function.comp_apply, hc0, hc9, hc6]
  exact consume_a123 x (by simpa only [he] using hz)
#print axioms reject_a123

theorem consume_a141 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 1=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a141 j) (chartVal x ∘ slot_a141)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys141_reflection_free_ninth_vs00x_orig=orig_a141 := by rfl
  have hall : (orig_a141).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a141 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys141_reflection_free_ninth_vs00x_orig x
  · intro raw hr
    have hr' : raw∈orig_a141 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys141_reflection_free_ninth_vs00x_unit_ideal
#print axioms consume_a141

theorem reject_a141 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 4≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a141 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 4)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a141=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a141,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 1=1 := by
    change (z 4)⁻¹*z 4=1
    exact inv_mul_cancel₀ hn
  exact consume_a141 x hi (by simpa only [he] using hz)
#print axioms reject_a141

theorem consume_a149 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 5 * x 2=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a149 j) (chartVal x ∘ slot_a149)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys149_reflection_free_ninth_xs10t_orig=orig_a149 := by rfl
  have hall : (orig_a149).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a149 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys149_reflection_free_ninth_xs10t_orig x
  · intro raw hr
    have hr' : raw∈orig_a149 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys149_reflection_free_ninth_xs10t_unit_ideal
#print axioms consume_a149

theorem reject_a149 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hn : z 5≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a149 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 9, (z 5)⁻¹ ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a149=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a149,Function.comp_apply, hc2, hc0, hc8, hc6, hc4]
  have hi : x 5*x 2=1 := by
    change (z 5)⁻¹*z 5=1
    exact inv_mul_cancel₀ hn
  exact consume_a149 x hi (by simpa only [he] using hz)
#print axioms reject_a149

end
end MultiplicationBudget.BReflection.Ninth

