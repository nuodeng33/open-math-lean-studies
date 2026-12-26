import BReflection.TransferResidueConsumer

import BReflection.TransferCerts.Batch04

import BReflection.NinthArchiveMap02

import BReflection.NinthArchiveMap03

import BReflection.NinthArchiveMap05

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem consume_a116 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K) (hi : x 7 * x 0=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a116 j) (chartVal x ∘ slot_a116)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys116_reflection_free_ninth_rf00d_orig=orig_a116 := by rfl
  have hall : (orig_a116).all (fun raw=>decide (unpackSPoly 173 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a116 x hi hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=173) MultiplicationBudget.BReflection.TransferCerts.sys116_reflection_free_ninth_rf00d_orig x
  · intro raw hr
    have hr' : raw∈orig_a116 := by simpa only [horig] using hr
    have he : unpackSPoly 173 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys116_reflection_free_ninth_rf00d_unit_ideal
#print axioms consume_a116

theorem reject_a116 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hn : z 1≠0)
    (hz : ∀ j,evalTerms (chartTerms mode_a116 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<8 then (![ z 1, z 3, z 4, z 5, z 6, z 7, z 8, (z 1)⁻¹ ] : Fin 8→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a116=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a116,Function.comp_apply, hc2, hc0, hc9]
  have hi : x 7*x 0=1 := by
    change (z 1)⁻¹*z 1=1
    exact inv_mul_cancel₀ hn
  exact consume_a116 x hi (by simpa only [he] using hz)
#print axioms reject_a116

theorem consume_a129 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a129 j) (chartVal x ∘ slot_a129)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys129_reflection_free_ninth_th01_orig=orig_a129 := by rfl
  have hall : (orig_a129).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a129 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys129_reflection_free_ninth_th01_orig x
  · intro raw hr
    have hr' : raw∈orig_a129 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys129_reflection_free_ninth_th01_unit_ideal
#print axioms consume_a129

theorem reject_a129 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc5 : z 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a129 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 4, z 6, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a129=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a129,Function.comp_apply, hc7, hc0, hc5]
  exact consume_a129 x (by simpa only [he] using hz)
#print axioms reject_a129

theorem consume_a133 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a133 j) (chartVal x ∘ slot_a133)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have horig : MultiplicationBudget.BReflection.TransferCerts.sys133_reflection_free_ninth_ts10_orig=orig_a133 := by rfl
  have hall : (orig_a133).all (fun raw=>decide (unpackSPoly 16 raw=unpackSPoly 512 raw))=true := by decide +kernel
  have hraw := kills_a133 x hz
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=16) MultiplicationBudget.BReflection.TransferCerts.sys133_reflection_free_ninth_ts10_orig x
  · intro raw hr
    have hr' : raw∈orig_a133 := by simpa only [horig] using hr
    have he : unpackSPoly 16 raw=unpackSPoly 512 raw := of_decide_eq_true (List.all_eq_true.mp hall raw hr')
    rw [he]
    exact hraw raw hr'
  · exact MultiplicationBudget.BReflection.TransferCerts.sys133_reflection_free_ninth_ts10_unit_ideal
#print axioms consume_a133

theorem reject_a133 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_a133 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 7, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_a133=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_a133,Function.comp_apply, hc2, hc0, hc8, hc5, hc6]
  exact consume_a133 x (by simpa only [he] using hz)
#print axioms reject_a133

end
end MultiplicationBudget.BReflection.Ninth

