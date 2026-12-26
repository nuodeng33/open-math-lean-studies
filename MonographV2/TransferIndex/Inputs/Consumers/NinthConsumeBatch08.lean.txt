import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch08

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a136 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a136 j) (chartVal x ∘ slot_a136)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys136_reflection_free_ninth_vs00c_orig=orig_a136 := by rfl
  have hall : (orig_a136).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a136 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys136_reflection_free_ninth_vs00c_orig x
  · intro raw hr
    have hr' : raw∈orig_a136 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys136_reflection_free_ninth_vs00c_unit_ideal
#print axioms consume_a136

theorem reject_a136 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1) (hn : z 7≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a136 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 9, (z 7)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a136=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a136,Function.comp_apply, hc2, hc0, hc8, hc3]
  have hi : x 6*x 4=1 := by
    change (z 7)⁻¹*z 7=1
    exact inv_mul_cancel₀ hn
  exact consume_a136 x hi (by simpa only [he] using hz)
#print axioms reject_a136

end
end MultiplicationBudget.BReflection.Ninth

