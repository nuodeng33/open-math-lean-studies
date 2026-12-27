import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch08

import BReflection.TenthGArchiveMap01

import BReflection.TenthGArchiveMap02

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a152 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a152 j) (chartVal x ∘ slot_a152)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys152_reflection_free_tenth_g_g001_orig=orig_a152 := by rfl
  have hall : (orig_a152).all (fun raw=>decide (unpackSPoly 14 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a152 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=14) MultiplicationBudget.BReflection.TransferCerts.sys152_reflection_free_tenth_g_g001_orig x
  · intro raw hr
    have hr' : raw∈orig_a152 := by simpa only [horig] using hr
    have he : unpackSPoly 14 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys152_reflection_free_tenth_g_g001_unit_ideal
#print axioms consume_a152

theorem reject_a152 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc7 : z 7=0) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a152 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 4, z 3, z 8, z 5, z 2 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a152=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a152,Function.comp_apply, hc0, hc7, hc6, hc9]
  exact consume_a152 x (by simpa only [he] using hz)
#print axioms reject_a152

theorem consume_a168 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a168 j) (chartVal x ∘ slot_a168)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys168_reflection_free_tenth_g_g700_orig=orig_a168 := by rfl
  have hall : (orig_a168).all (fun raw=>decide (unpackSPoly 37 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a168 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=37) MultiplicationBudget.BReflection.TransferCerts.sys168_reflection_free_tenth_g_g700_orig x
  · intro raw hr
    have hr' : raw∈orig_a168 := by simpa only [horig] using hr
    have he : unpackSPoly 37 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys168_reflection_free_tenth_g_g700_unit_ideal
#print axioms consume_a168

theorem reject_a168 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a168 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 4, z 3, z 8, z 5, z 7 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a168=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a168,Function.comp_apply, hc0, hc2, hc6, hc9]
  exact consume_a168 x (by simpa only [he] using hz)
#print axioms reject_a168

theorem consume_a173 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a173 j) (chartVal x ∘ slot_a173)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys173_reflection_free_tenth_g_g721_orig=orig_a173 := by rfl
  have hall : (orig_a173).all (fun raw=>decide (unpackSPoly 5 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a173 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=5) MultiplicationBudget.BReflection.TransferCerts.sys173_reflection_free_tenth_g_g721_orig x
  · intro raw hr
    have hr' : raw∈orig_a173 := by simpa only [horig] using hr
    have he : unpackSPoly 5 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys173_reflection_free_tenth_g_g721_unit_ideal
#print axioms consume_a173

theorem reject_a173 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=1) (hc6 : z 6=0) (hc4 : z 4=1) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a173 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 8, z 5 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a173=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a173,Function.comp_apply, hc0, hc7, hc2, hc6, hc4, hc9]
  exact consume_a173 x (by simpa only [he] using hz)
#print axioms reject_a173

end
end MultiplicationBudget.BReflection.TenthG

