import BReflection.TransferResidueConsumer

import BReflection.TransferExtra.Sys109

import BReflection.NinthArchiveMap02

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a109 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a109 j) (chartVal x ∘ slot_a109)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferExtra.sys109_reflection_free_ninth_f00_orig=orig_a109 := by rfl
  have hall : (orig_a109).all (fun raw=>decide (unpackSPoly 141 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a109 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=141) MultiplicationBudget.BReflection.TransferExtra.sys109_reflection_free_ninth_f00_orig x
  · intro raw hr
    have hr' : raw∈orig_a109 := by simpa only [horig] using hr
    have he : unpackSPoly 141 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferExtra.sys109_reflection_free_ninth_f00_unit_ideal
#print axioms consume_a109

theorem reject_a109 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a109 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, z 9 ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a109=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a109,Function.comp_apply, hc2, hc0]
  exact consume_a109 x (by simpa only [he] using hz)
#print axioms reject_a109

end
end MultiplicationBudget.BReflection.Ninth

