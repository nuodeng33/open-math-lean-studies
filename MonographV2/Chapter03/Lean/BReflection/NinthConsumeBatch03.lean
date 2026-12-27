import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch03

import BReflection.NinthArchiveMap01

import BReflection.NinthArchiveMap04

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a114 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a114 j) (chartVal x ∘ slot_a114)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys114_reflection_free_ninth_h11_orig=orig_a114 := by rfl
  have hall : (orig_a114).all (fun raw=>decide (unpackSPoly 14 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a114 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=14) MultiplicationBudget.BReflection.TransferCerts.sys114_reflection_free_ninth_h11_orig x
  · intro raw hr
    have hr' : raw∈orig_a114 := by simpa only [horig] using hr
    have he : unpackSPoly 14 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys114_reflection_free_ninth_h11_unit_ideal
#print axioms consume_a114

theorem reject_a114 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a114 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 4, z 5, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a114=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a114,Function.comp_apply, hc7, hc0, hc6]
  exact consume_a114 x (by simpa only [he] using hz)
#print axioms reject_a114

theorem consume_a147 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 5 * x 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a147 j) (chartVal x ∘ slot_a147)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys147_reflection_free_ninth_xs10d_orig=orig_a147 := by rfl
  have hall : (orig_a147).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a147 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys147_reflection_free_ninth_xs10d_orig x
  · intro raw hr
    have hr' : raw∈orig_a147 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys147_reflection_free_ninth_xs10d_unit_ideal
#print axioms consume_a147

theorem reject_a147 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hn : z 1≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a147 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 9, (z 1)⁻¹ ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a147=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a147,Function.comp_apply, hc2, hc0, hc8, hc6, hc4]
  have hi : x 5*x 0=1 := by
    change (z 1)⁻¹*z 1=1
    exact inv_mul_cancel₀ hn
  exact consume_a147 x hi (by simpa only [he] using hz)
#print axioms reject_a147

end
end MultiplicationBudget.BReflection.Ninth

