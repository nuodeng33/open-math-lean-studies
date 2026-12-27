import BReflection.TenthGConstantMap01

namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem reject_c_g031 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc7 : z 7=0) (hc3 : z 3=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g031 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 2, z 4, z 5, z 8 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g031=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g031,Function.comp_apply, hc0, hc7, hc3, hc6, hc9]
  exact constant_c_g031 x (by simpa only [he] using hz)
#print axioms reject_c_g031

theorem reject_c_g731 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=1) (hc3 : z 3=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g731 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 4, z 5, z 8 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g731=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g731,Function.comp_apply, hc0, hc7, hc2, hc3, hc6, hc9]
  exact constant_c_g731 x (by simpa only [he] using hz)
#print axioms reject_c_g731

theorem reject_c_g401 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g401 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 4, z 5 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g401=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g401,Function.comp_apply, hc0, hc7, hc2, hc8, hc6, hc9]
  exact constant_c_g401 x (by simpa only [he] using hz)
#print axioms reject_c_g401

theorem reject_c_g411 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc1 : z 1=1) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g411 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<3 then (![ z 3, z 4, z 5 ] : Fin 3→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g411=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g411,Function.comp_apply, hc0, hc7, hc1, hc2, hc8, hc6, hc9]
  exact constant_c_g411 x (by simpa only [he] using hz)
#print axioms reject_c_g411

theorem reject_c_g420 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g420 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 5, z 7 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g420=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g420,Function.comp_apply, hc0, hc2, hc8, hc6, hc4, hc9]
  exact constant_c_g420 x (by simpa only [he] using hz)
#print axioms reject_c_g420

theorem reject_c_g421 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g421 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<3 then (![ z 1, z 3, z 5 ] : Fin 3→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g421=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g421,Function.comp_apply, hc0, hc7, hc2, hc8, hc6, hc4, hc9]
  exact constant_c_g421 x (by simpa only [he] using hz)
#print axioms reject_c_g421

theorem reject_c_g430 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc2 : z 2=0) (hc3 : z 3=1) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g430 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 4, z 5, z 7 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g430=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g430,Function.comp_apply, hc0, hc2, hc3, hc8, hc6, hc9]
  exact constant_c_g430 x (by simpa only [he] using hz)
#print axioms reject_c_g430

theorem reject_c_g431 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=0) (hc3 : z 3=1) (hc8 : z 8=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g431 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<3 then (![ z 1, z 4, z 5 ] : Fin 3→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g431=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g431,Function.comp_apply, hc0, hc7, hc2, hc3, hc8, hc6, hc9]
  exact constant_c_g431 x (by simpa only [he] using hz)
#print axioms reject_c_g431

theorem reject_c_g451 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=0) (hc7 : z 7=0) (hc2 : z 2=0) (hc8 : z 8=1) (hc5 : z 5=1) (hc6 : z 6=0) (hc9 : z 9=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_g451 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<3 then (![ z 1, z 3, z 4 ] : Fin 3→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_g451=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_g451,Function.comp_apply, hc0, hc7, hc2, hc8, hc5, hc6, hc9]
  exact constant_c_g451 x (by simpa only [he] using hz)
#print axioms reject_c_g451

end
end MultiplicationBudget.BReflection.TenthG

