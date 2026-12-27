import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch13

import BReflection.NinthArchiveMap01

import BReflection.NinthArchiveMap04

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a104 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a104 j) (chartVal x ∘ slot_a104)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys104_reflection_free_ninth_dh01_orig=orig_a104 := by rfl
  have hall : (orig_a104).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a104 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys104_reflection_free_ninth_dh01_orig x
  · intro raw hr
    have hr' : raw∈orig_a104 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys104_reflection_free_ninth_dh01_unit_ideal
#print axioms consume_a104

theorem reject_a104 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc0 : z 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a104 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 2, z 3, z 4, z 5, z 6, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a104=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a104,Function.comp_apply, hc7, hc1, hc0]
  exact consume_a104 x (by simpa only [he] using hz)
#print axioms reject_a104

theorem consume_a105 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a105 j) (chartVal x ∘ slot_a105)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys105_reflection_free_ninth_dh10_orig=orig_a105 := by rfl
  have hall : (orig_a105).all (fun raw=>decide (unpackSPoly 37 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a105 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=37) MultiplicationBudget.BReflection.TransferCerts.sys105_reflection_free_ninth_dh10_orig x
  · intro raw hr
    have hr' : raw∈orig_a105 := by simpa only [horig] using hr
    have he : unpackSPoly 37 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys105_reflection_free_ninth_dh10_unit_ideal
#print axioms consume_a105

theorem reject_a105 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc1 : z 1=1) (hc0 : z 0=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a105 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 2, z 3, z 4, z 5, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a105=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a105,Function.comp_apply, hc1, hc0, hc6]
  exact consume_a105 x (by simpa only [he] using hz)
#print axioms reject_a105

theorem consume_a107 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a107 j) (chartVal x ∘ slot_a107)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys107_reflection_free_ninth_ds00_orig=orig_a107 := by rfl
  have hall : (orig_a107).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a107 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys107_reflection_free_ninth_ds00_orig x
  · intro raw hr
    have hr' : raw∈orig_a107 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys107_reflection_free_ninth_ds00_unit_ideal
#print axioms consume_a107

theorem reject_a107 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc1 : z 1=1) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a107 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 3, z 4, z 5, z 6, z 7, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a107=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a107,Function.comp_apply, hc1, hc2, hc0, hc8]
  exact consume_a107 x (by simpa only [he] using hz)
#print axioms reject_a107

theorem consume_a117 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 6=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a117 j) (chartVal x ∘ slot_a117)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys117_reflection_free_ninth_rf00s_orig=orig_a117 := by rfl
  have hall : (orig_a117).all (fun raw=>decide (unpackSPoly 91 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a117 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=91) MultiplicationBudget.BReflection.TransferCerts.sys117_reflection_free_ninth_rf00s_orig x
  · intro raw hr
    have hr' : raw∈orig_a117 := by simpa only [horig] using hr
    have he : unpackSPoly 91 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys117_reflection_free_ninth_rf00s_unit_ideal
#print axioms consume_a117

theorem reject_a117 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 8≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a117 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 8)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a117=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a117,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 6=1 := by
    change (z 8)⁻¹*z 8=1
    exact inv_mul_cancel₀ hn
  exact consume_a117 x hi (by simpa only [he] using hz)
#print axioms reject_a117

theorem consume_a124 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a124 j) (chartVal x ∘ slot_a124)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys124_reflection_free_ninth_s00_orig=orig_a124 := by rfl
  have hall : (orig_a124).all (fun raw=>decide (unpackSPoly 18 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a124 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=18) MultiplicationBudget.BReflection.TransferCerts.sys124_reflection_free_ninth_s00_orig x
  · intro raw hr
    have hr' : raw∈orig_a124 := by simpa only [horig] using hr
    have he : unpackSPoly 18 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys124_reflection_free_ninth_s00_unit_ideal
#print axioms consume_a124

theorem reject_a124 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a124 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a124=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a124,Function.comp_apply, hc2, hc0, hc8]
  exact consume_a124 x (by simpa only [he] using hz)
#print axioms reject_a124

theorem consume_a125 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a125 j) (chartVal x ∘ slot_a125)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys125_reflection_free_ninth_s10_orig=orig_a125 := by rfl
  have hall : (orig_a125).all (fun raw=>decide (unpackSPoly 18 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a125 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=18) MultiplicationBudget.BReflection.TransferCerts.sys125_reflection_free_ninth_s10_orig x
  · intro raw hr
    have hr' : raw∈orig_a125 := by simpa only [horig] using hr
    have he : unpackSPoly 18 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys125_reflection_free_ninth_s10_unit_ideal
#print axioms consume_a125

theorem reject_a125 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a125 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 7, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a125=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a125,Function.comp_apply, hc2, hc0, hc8, hc6]
  exact consume_a125 x (by simpa only [he] using hz)
#print axioms reject_a125

end
end MultiplicationBudget.BReflection.Ninth

