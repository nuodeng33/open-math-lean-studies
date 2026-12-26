import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch11

import BReflection.NinthArchiveMap04

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a150 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 5 * x 1=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a150 j) (chartVal x ∘ slot_a150)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys150_reflection_free_ninth_xs10v_orig=orig_a150 := by rfl
  have hall : (orig_a150).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a150 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys150_reflection_free_ninth_xs10v_orig x
  · intro raw hr
    have hr' : raw∈orig_a150 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys150_reflection_free_ninth_xs10v_unit_ideal
#print axioms consume_a150

theorem reject_a150 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hn : z 3≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a150 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 9, (z 3)⁻¹ ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a150=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a150,Function.comp_apply, hc2, hc0, hc8, hc6, hc4]
  have hi : x 5*x 1=1 := by
    change (z 3)⁻¹*z 3=1
    exact inv_mul_cancel₀ hn
  exact consume_a150 x hi (by simpa only [he] using hz)
#print axioms reject_a150

end
end MultiplicationBudget.BReflection.Ninth

