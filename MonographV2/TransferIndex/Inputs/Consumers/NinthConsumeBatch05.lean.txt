import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch05

import BReflection.NinthArchiveMap03

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a102 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a102 j) (chartVal x ∘ slot_a102)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys102_reflection_free_ninth_df01_orig=orig_a102 := by rfl
  have hall : (orig_a102).all (fun raw=>decide (unpackSPoly 11 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a102 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) MultiplicationBudget.BReflection.TransferCerts.sys102_reflection_free_ninth_df01_orig x
  · intro raw hr
    have hr' : raw∈orig_a102 := by simpa only [horig] using hr
    have he : unpackSPoly 11 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys102_reflection_free_ninth_df01_unit_ideal
#print axioms consume_a102

theorem reject_a102 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc2 : z 2=1) (hc0 : z 0=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a102 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 3, z 4, z 5, z 6, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a102=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a102,Function.comp_apply, hc7, hc1, hc2, hc0]
  exact consume_a102 x (by simpa only [he] using hz)
#print axioms reject_a102

theorem consume_a121 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 2=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a121 j) (chartVal x ∘ slot_a121)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys121_reflection_free_ninth_rf00x_orig=orig_a121 := by rfl
  have hall : (orig_a121).all (fun raw=>decide (unpackSPoly 179 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a121 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=179) MultiplicationBudget.BReflection.TransferCerts.sys121_reflection_free_ninth_rf00x_orig x
  · intro raw hr
    have hr' : raw∈orig_a121 := by simpa only [horig] using hr
    have he : unpackSPoly 179 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys121_reflection_free_ninth_rf00x_unit_ideal
#print axioms consume_a121

theorem reject_a121 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 4≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a121 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 4)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a121=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a121,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 2=1 := by
    change (z 4)⁻¹*z 4=1
    exact inv_mul_cancel₀ hn
  exact consume_a121 x hi (by simpa only [he] using hz)
#print axioms reject_a121

end
end MultiplicationBudget.BReflection.Ninth

