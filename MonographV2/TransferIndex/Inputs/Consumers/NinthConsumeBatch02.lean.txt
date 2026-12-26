import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch02

import BReflection.NinthArchiveMap01

import BReflection.NinthArchiveMap04

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a119 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a119 j) (chartVal x ∘ slot_a119)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys119_reflection_free_ninth_rf00u_orig=orig_a119 := by rfl
  have hall : (orig_a119).all (fun raw=>decide (unpackSPoly 73 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a119 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=73) MultiplicationBudget.BReflection.TransferCerts.sys119_reflection_free_ninth_rf00u_orig x
  · intro raw hr
    have hr' : raw∈orig_a119 := by simpa only [horig] using hr
    have he : unpackSPoly 73 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys119_reflection_free_ninth_rf00u_unit_ideal
#print axioms consume_a119

theorem reject_a119 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 6≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a119 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 6)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a119=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a119,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 4=1 := by
    change (z 6)⁻¹*z 6=1
    exact inv_mul_cancel₀ hn
  exact consume_a119 x hi (by simpa only [he] using hz)
#print axioms reject_a119

theorem consume_a145 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a145 j) (chartVal x ∘ slot_a145)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys145_reflection_free_ninth_xh10_orig=orig_a145 := by rfl
  have hall : (orig_a145).all (fun raw=>decide (unpackSPoly 37 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a145 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=37) MultiplicationBudget.BReflection.TransferCerts.sys145_reflection_free_ninth_xh10_orig x
  · intro raw hr
    have hr' : raw∈orig_a145 := by simpa only [horig] using hr
    have he : unpackSPoly 37 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys145_reflection_free_ninth_xh10_unit_ideal
#print axioms consume_a145

theorem reject_a145 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a145 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 5, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a145=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a145,Function.comp_apply, hc0, hc6, hc4]
  exact consume_a145 x (by simpa only [he] using hz)
#print axioms reject_a145

theorem consume_a146 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 5 * x 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a146 j) (chartVal x ∘ slot_a146)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys146_reflection_free_ninth_xs10c_orig=orig_a146 := by rfl
  have hall : (orig_a146).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a146 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys146_reflection_free_ninth_xs10c_orig x
  · intro raw hr
    have hr' : raw∈orig_a146 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys146_reflection_free_ninth_xs10c_unit_ideal
#print axioms consume_a146

theorem reject_a146 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hn : z 7≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a146 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 9, (z 7)⁻¹ ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a146=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a146,Function.comp_apply, hc2, hc0, hc8, hc6, hc4]
  have hi : x 5*x 3=1 := by
    change (z 7)⁻¹*z 7=1
    exact inv_mul_cancel₀ hn
  exact consume_a146 x hi (by simpa only [he] using hz)
#print axioms reject_a146

end
end MultiplicationBudget.BReflection.Ninth

