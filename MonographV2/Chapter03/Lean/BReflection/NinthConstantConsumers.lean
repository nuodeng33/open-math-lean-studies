import BReflection.NinthConstantMap01

import BReflection.NinthConstantMap02

import BReflection.NinthConstantMap03

import BReflection.NinthConstantMap04

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem reject_c_xh01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xh01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 5, z 6, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xh01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xh01,Function.comp_apply, hc7, hc0, hc4]
  exact constant_c_xh01 x (by simpa only [he] using hz)
#print axioms reject_c_xh01

theorem reject_c_xh11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xh11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 2, z 3, z 5, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xh11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xh11,Function.comp_apply, hc7, hc0, hc6, hc4]
  exact constant_c_xh11 x (by simpa only [he] using hz)
#print axioms reject_c_xh11

theorem reject_c_vh10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc0 : z 0=1) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vh10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 4, z 5, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vh10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vh10,Function.comp_apply, hc0, hc6, hc3]
  exact constant_c_vh10 x (by simpa only [he] using hz)
#print axioms reject_c_vh10

theorem reject_c_vh11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vh11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 2, z 4, z 5, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vh11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vh11,Function.comp_apply, hc7, hc0, hc6, hc3]
  exact constant_c_vh11 x (by simpa only [he] using hz)
#print axioms reject_c_vh11

theorem reject_c_rh01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc9 : z 9=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rh01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 2, z 3, z 4, z 5, z 6, z 8 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rh01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rh01,Function.comp_apply, hc7, hc0, hc9]
  exact constant_c_rh01 x (by simpa only [he] using hz)
#print axioms reject_c_rh01

theorem reject_c_rh11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc0 : z 0=1) (hc9 : z 9=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rh11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 2, z 3, z 4, z 5, z 8 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rh11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rh11,Function.comp_apply, hc7, hc0, hc9, hc6]
  exact constant_c_rh11 x (by simpa only [he] using hz)
#print axioms reject_c_rh11

theorem reject_c_f10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_f10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 3, z 4, z 5, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_f10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_f10,Function.comp_apply, hc2, hc0, hc6]
  exact constant_c_f10 x (by simpa only [he] using hz)
#print axioms reject_c_f10

theorem reject_c_f11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_f11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_f11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_f11,Function.comp_apply, hc7, hc2, hc0, hc6]
  exact constant_c_f11 x (by simpa only [he] using hz)
#print axioms reject_c_f11

theorem reject_c_df10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc1 : z 1=1) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_df10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 3, z 4, z 5, z 7, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_df10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_df10,Function.comp_apply, hc1, hc2, hc0, hc6]
  exact constant_c_df10 x (by simpa only [he] using hz)
#print axioms reject_c_df10

theorem reject_c_df11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_df11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 3, z 4, z 5, z 8, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_df11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_df11,Function.comp_apply, hc7, hc1, hc2, hc0, hc6]
  exact constant_c_df11 x (by simpa only [he] using hz)
#print axioms reject_c_df11

theorem reject_c_xf10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xf10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 7, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xf10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xf10,Function.comp_apply, hc2, hc0, hc6, hc4]
  exact constant_c_xf10 x (by simpa only [he] using hz)
#print axioms reject_c_xf10

theorem reject_c_xf11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xf11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 5, z 8, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xf11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xf11,Function.comp_apply, hc7, hc2, hc0, hc6, hc4]
  exact constant_c_xf11 x (by simpa only [he] using hz)
#print axioms reject_c_xf11

theorem reject_c_vf00 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vf00 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<7 then (![ z 1, z 4, z 5, z 6, z 7, z 8, z 9 ] : Fin 7→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vf00=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vf00,Function.comp_apply, hc2, hc0, hc3]
  exact constant_c_vf00 x (by simpa only [he] using hz)
#print axioms reject_c_vf00

theorem reject_c_vf01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vf01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 4, z 5, z 6, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vf01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vf01,Function.comp_apply, hc7, hc2, hc0, hc3]
  exact constant_c_vf01 x (by simpa only [he] using hz)
#print axioms reject_c_vf01

theorem reject_c_vf10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vf10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 4, z 5, z 7, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vf10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vf10,Function.comp_apply, hc2, hc0, hc6, hc3]
  exact constant_c_vf10 x (by simpa only [he] using hz)
#print axioms reject_c_vf10

theorem reject_c_vf11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vf11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 5, z 8, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vf11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vf11,Function.comp_apply, hc7, hc2, hc0, hc6, hc3]
  exact constant_c_vf11 x (by simpa only [he] using hz)
#print axioms reject_c_vf11

theorem reject_c_tf10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_tf10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 7, z 8, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_tf10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_tf10,Function.comp_apply, hc2, hc0, hc5, hc6]
  exact constant_c_tf10 x (by simpa only [he] using hz)
#print axioms reject_c_tf10

theorem reject_c_tf11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_tf11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 8, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_tf11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_tf11,Function.comp_apply, hc7, hc2, hc0, hc5, hc6]
  exact constant_c_tf11 x (by simpa only [he] using hz)
#print axioms reject_c_tf11

theorem reject_c_rf01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rf01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 6, z 8 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rf01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rf01,Function.comp_apply, hc7, hc2, hc0, hc9]
  exact constant_c_rf01 x (by simpa only [he] using hz)
#print axioms reject_c_rf01

theorem reject_c_rf10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rf10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 7, z 8 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rf10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rf10,Function.comp_apply, hc2, hc0, hc9, hc6]
  exact constant_c_rf10 x (by simpa only [he] using hz)
#print axioms reject_c_rf10

theorem reject_c_rf11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rf11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 5, z 8 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rf11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rf11,Function.comp_apply, hc7, hc2, hc0, hc9, hc6]
  exact constant_c_rf11 x (by simpa only [he] using hz)
#print axioms reject_c_rf11

theorem reject_c_s01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_s01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 6, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_s01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_s01,Function.comp_apply, hc7, hc2, hc0, hc8]
  exact constant_c_s01 x (by simpa only [he] using hz)
#print axioms reject_c_s01

theorem reject_c_s11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_s11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 5, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_s11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_s11,Function.comp_apply, hc7, hc2, hc0, hc8, hc6]
  exact constant_c_s11 x (by simpa only [he] using hz)
#print axioms reject_c_s11

theorem reject_c_ds01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_ds01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 3, z 4, z 5, z 6, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_ds01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_ds01,Function.comp_apply, hc7, hc1, hc2, hc0, hc8]
  exact constant_c_ds01 x (by simpa only [he] using hz)
#print axioms reject_c_ds01

theorem reject_c_ds11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc1 : z 1=1) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_ds11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 3, z 4, z 5, z 9 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_ds11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_ds11,Function.comp_apply, hc7, hc1, hc2, hc0, hc8, hc6]
  exact constant_c_ds11 x (by simpa only [he] using hz)
#print axioms reject_c_ds11

theorem reject_c_xs00 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xs00 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 5, z 6, z 7, z 9 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xs00=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xs00,Function.comp_apply, hc2, hc0, hc8, hc4]
  exact constant_c_xs00 x (by simpa only [he] using hz)
#print axioms reject_c_xs00

theorem reject_c_xs01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xs01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 5, z 6, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xs01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xs01,Function.comp_apply, hc7, hc2, hc0, hc8, hc4]
  exact constant_c_xs01 x (by simpa only [he] using hz)
#print axioms reject_c_xs01

theorem reject_c_xs11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_xs11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 5, z 9 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_xs11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_xs11,Function.comp_apply, hc7, hc2, hc0, hc8, hc6, hc4]
  exact constant_c_xs11 x (by simpa only [he] using hz)
#print axioms reject_c_xs11

theorem reject_c_vs01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vs01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 5, z 6, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vs01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vs01,Function.comp_apply, hc7, hc2, hc0, hc8, hc3]
  exact constant_c_vs01 x (by simpa only [he] using hz)
#print axioms reject_c_vs01

theorem reject_c_vs10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vs10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 4, z 5, z 7, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vs10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vs10,Function.comp_apply, hc2, hc0, hc8, hc6, hc3]
  exact constant_c_vs10 x (by simpa only [he] using hz)
#print axioms reject_c_vs10

theorem reject_c_vs11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_vs11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 4, z 5, z 9 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_vs11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_vs11,Function.comp_apply, hc7, hc2, hc0, hc8, hc6, hc3]
  exact constant_c_vs11 x (by simpa only [he] using hz)
#print axioms reject_c_vs11

theorem reject_c_ts01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc5 : z 5=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_ts01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 6, z 9 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_ts01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_ts01,Function.comp_apply, hc7, hc2, hc0, hc8, hc5]
  exact constant_c_ts01 x (by simpa only [he] using hz)
#print axioms reject_c_ts01

theorem reject_c_ts11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc5 : z 5=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_ts11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 4, z 9 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_ts11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_ts11,Function.comp_apply, hc7, hc2, hc0, hc8, hc5, hc6]
  exact constant_c_ts11 x (by simpa only [he] using hz)
#print axioms reject_c_ts11

theorem reject_c_rs00 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc9 : z 9=1) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rs00 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<6 then (![ z 1, z 3, z 4, z 5, z 6, z 7 ] : Fin 6→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rs00=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rs00,Function.comp_apply, hc2, hc0, hc9, hc8]
  exact constant_c_rs00 x (by simpa only [he] using hz)
#print axioms reject_c_rs00

theorem reject_c_rs01 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc9 : z 9=1) (hc8 : z 8=1)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rs01 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 5, z 6 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rs01=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rs01,Function.comp_apply, hc7, hc2, hc0, hc9, hc8]
  exact constant_c_rs01 x (by simpa only [he] using hz)
#print axioms reject_c_rs01

theorem reject_c_rs10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc9 : z 9=1) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rs10 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<5 then (![ z 1, z 3, z 4, z 5, z 7 ] : Fin 5→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rs10=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rs10,Function.comp_apply, hc2, hc0, hc9, hc8, hc6]
  exact constant_c_rs10 x (by simpa only [he] using hz)
#print axioms reject_c_rs10

theorem reject_c_rs11 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc7 : z 7=0) (hc2 : z 2=0) (hc0 : z 0=0) (hc9 : z 9=1) (hc8 : z 8=1) (hc6 : z 6=0)
    (hz : ∀ j,evalTerms (chartTerms mode_c_rs11 j) z=0) : False := by
  let x : ℕ→K:=fun i=>if h:i<4 then (![ z 1, z 3, z 4, z 5 ] : Fin 4→K) ⟨i,h⟩ else 0
  have he : chartVal x ∘ slot_c_rs11=z := by
    funext i; fin_cases i <;> norm_num [chartVal,x,slot_c_rs11,Function.comp_apply, hc7, hc2, hc0, hc9, hc8, hc6]
  exact constant_c_rs11 x (by simpa only [he] using hz)
#print axioms reject_c_rs11

end
end MultiplicationBudget.BReflection.Ninth

