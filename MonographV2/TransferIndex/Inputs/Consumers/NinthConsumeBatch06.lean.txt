import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch06

import BReflection.NinthArchiveMap01

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a106 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a106 j) (chartVal x ∘ slot_a106)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys106_reflection_free_ninth_dh11_orig=orig_a106 := by rfl
  have hall : (orig_a106).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a106 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys106_reflection_free_ninth_dh11_orig x
  · intro raw hr
    have hr' : raw∈orig_a106 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys106_reflection_free_ninth_dh11_unit_ideal
#print axioms consume_a106

theorem reject_a106 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc0 : z 0=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a106 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 2, z 3, z 4, z 5, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a106=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a106,Function.comp_apply, hc7, hc1, hc0, hc6]
  exact consume_a106 x (by simpa only [he] using hz)
#print axioms reject_a106

theorem consume_a112 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a112 j) (chartVal x ∘ slot_a112)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys112_reflection_free_ninth_h01_orig=orig_a112 := by rfl
  have hall : (orig_a112).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a112 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys112_reflection_free_ninth_h01_orig x
  · intro raw hr
    have hr' : raw∈orig_a112 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys112_reflection_free_ninth_h01_unit_ideal
#print axioms consume_a112

theorem reject_a112 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a112 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 2, z 3, z 4, z 5, z 6, z 8, z 9 ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a112=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a112,Function.comp_apply, hc7, hc0]
  exact consume_a112 x (by simpa only [he] using hz)
#print axioms reject_a112

theorem consume_a118 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a118 j) (chartVal x ∘ slot_a118)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys118_reflection_free_ninth_rf00t_orig=orig_a118 := by rfl
  have hall : (orig_a118).all (fun raw=>decide (unpackSPoly 108 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a118 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=108) MultiplicationBudget.BReflection.TransferCerts.sys118_reflection_free_ninth_rf00t_orig x
  · intro raw hr
    have hr' : raw∈orig_a118 := by simpa only [horig] using hr
    have he : unpackSPoly 108 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys118_reflection_free_ninth_rf00t_unit_ideal
#print axioms consume_a118

theorem reject_a118 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 5≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a118 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 5)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a118=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a118,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 3=1 := by
    change (z 5)⁻¹*z 5=1
    exact inv_mul_cancel₀ hn
  exact consume_a118 x hi (by simpa only [he] using hz)
#print axioms reject_a118

theorem consume_a127 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a127 j) (chartVal x ∘ slot_a127)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys127_reflection_free_ninth_tf01_orig=orig_a127 := by rfl
  have hall : (orig_a127).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a127 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys127_reflection_free_ninth_tf01_orig x
  · intro raw hr
    have hr' : raw∈orig_a127 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys127_reflection_free_ninth_tf01_unit_ideal
#print axioms consume_a127

theorem reject_a127 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc5 : z 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a127 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 6, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a127=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a127,Function.comp_apply, hc7, hc2, hc0, hc5]
  exact consume_a127 x (by simpa only [he] using hz)
#print axioms reject_a127

theorem consume_a132 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a132 j) (chartVal x ∘ slot_a132)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys132_reflection_free_ninth_ts00_orig=orig_a132 := by rfl
  have hall : (orig_a132).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a132 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys132_reflection_free_ninth_ts00_orig x
  · intro raw hr
    have hr' : raw∈orig_a132 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys132_reflection_free_ninth_ts00_unit_ideal
#print axioms consume_a132

theorem reject_a132 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc5 : z 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a132 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 6, z 7, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a132=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a132,Function.comp_apply, hc2, hc0, hc8, hc5]
  exact consume_a132 x (by simpa only [he] using hz)
#print axioms reject_a132

end
end MultiplicationBudget.BReflection.Ninth

