import BReflection.TransferResidueConsumer

import BReflection.TransferExtra.Sys158

import BReflection.TenthGArchiveMap01

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a158 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 6 * x 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a158 j) (chartVal x ∘ slot_a158)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferExtra.sys158_reflection_free_tenth_g_g030d_orig=orig_a158 := by rfl
  have hall : (orig_a158).all (fun raw=>decide (unpackSPoly 419 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a158 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=419) MultiplicationBudget.BReflection.TransferExtra.sys158_reflection_free_tenth_g_g030d_orig x
  · intro raw hr
    have hr' : raw∈orig_a158 := by simpa only [horig] using hr
    have he : unpackSPoly 419 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferExtra.sys158_reflection_free_tenth_g_g030d_unit_ideal
#print axioms consume_a158

theorem reject_a158 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc3 : z 3=1) (hc6 : z 6=0) (hc9 : z 9=0) (hn : z 1≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a158 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 8, z 5, z 7, z 2, (z 1)⁻¹ ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a158=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a158,Function.comp_apply, hc0, hc3, hc6, hc9]
  have hi : x 6*x 0=1 := by
    change (z 1)⁻¹*z 1=1
    exact inv_mul_cancel₀ hn
  exact consume_a158 x hi (by simpa only [he] using hz)
#print axioms reject_a158

end
end MultiplicationBudget.BReflection.TenthG

