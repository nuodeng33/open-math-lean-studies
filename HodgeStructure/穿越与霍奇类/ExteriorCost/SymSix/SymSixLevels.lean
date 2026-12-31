import SymSixSnap

namespace SymCost
open Finset

variable {x y : Vec 6} {A B : Point 6} {S : Finset (Point 6)}

theorem constant_zero (hs : S ⊆ cloud 6 3) (hc : Plain x) : sweep S x = 0 := by
  obtain ⟨v,hv⟩ := hc
  apply sum_eq_zero
  intro P hp
  unfold score
  simp_rw [hv]
  rw [← sum_mul,vector_sum,univ_inter,card_univ,Fintype.card_fin,cloud_iff.mp (hs hp)]
  norm_num

theorem sweep_linear (x y : Vec 6) (u v : ℚ) (S : Finset (Point 6)) :
    sweep S (fun i => u*x i+v*y i) = u*sweep S x+v*sweep S y := by
  unfold sweep score
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro P _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (by intros;ring)

theorem flip_vector (A : Point 6) :
    vector Aᶜ = -vector A := by
  funext i
  by_cases hi : i ∈ A <;> simp [vector,hi]

theorem scale_vector (S : Finset (Point 6)) (A : Point 6) :
    sweep S (vector Aᶜ) = -sweep S (vector A) := by
  rw [flip_vector]
  simp [sweep,score]

theorem choose_side (S : Finset (Point 6)) (A : Point 6) (d : ℚ)
    (hd : -1 ≤ d ∧ d ≤ 1) :
    ∃ B : Point 6, (#B=#A ∨ #B=6-#A) ∧ d*sweep S (vector A) ≤ sweep S (vector B) := by
  by_cases h : 0 ≤ sweep S (vector A)
  · exact ⟨A,Or.inl rfl,by simpa using mul_le_mul_of_nonneg_right hd.2 h⟩
  · refine ⟨Aᶜ,Or.inr (by rw [card_compl,Fintype.card_fin]),?_⟩
    rw [scale_vector]
    simpa using mul_le_mul_of_nonpos_right hd.1 (le_of_not_ge h)

theorem level_sweep (hs : S ⊆ cloud 6 3) (hx : Bounded x)
    (hi : 0<#A) (hj : #A<6) {u v : ℚ}
    (hu : ∀ i ∈ A, x i=u) (hv : ∀ i ∉ A, x i=v) :
    ∃ B : Point 6, (#B=#A ∨ #B=6-#A) ∧ sweep S x ≤ sweep S (vector B) := by
  obtain ⟨i,hi⟩ := card_pos.mp hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<#Aᶜ by rw [card_compl,Fintype.card_fin];omega)
  have h₁ := hx i
  have h₂ := hx j
  rw [hu i hi] at h₁
  rw [hv j (mem_compl.mp hj)] at h₂
  have hd : -1 ≤ (u-v)/2 ∧ (u-v)/2 ≤ 1 := by constructor <;> linarith
  have he : x = fun k => (u-v)/2*vector A k + (u+v)/2*(1:ℚ) := by
    funext k
    by_cases ha : k ∈ A
    · rw [hu k ha];simp [vector,ha];ring
    · rw [hv k ha];simp [vector,ha];ring
  have hf := sweep_linear (vector A) (fun _ => 1) ((u-v)/2) ((u+v)/2) S
  rw [constant_zero hs (show Plain (fun _ => 1) from ⟨_,fun _ => rfl⟩),mul_zero,add_zero] at hf
  rw [he,hf]
  exact choose_side S A _ hd

theorem one_limit (hs : S ⊆ cloud 6 3) (hx : Bounded x) (he : Single x) :
    sweep S x ≤ 20 ∧ 3*sweep S x ≤ 4*(#S:ℚ)+20 := by
  obtain ⟨v,i,hi⟩ := he
  obtain ⟨B,hb,hc⟩ := level_sweep (A:={i}) (u:=x i) (v:=v) hs hx
    (by simp) (by simp) (by simp) (by simpa using hi)
  rw [card_singleton] at hb
  have hh := six_charge #B (by omega)
  have h₁ : (room 3 #B:ℚ) ≤ 20 := by exact_mod_cast hh.2.2.1 (by omega)
  have h₂ : (hold 3 #B:ℚ) ≤ 20 := by exact_mod_cast hh.2.1 (by omega)
  exact ⟨hc.trans ((winner_bound B rfl hs).1.trans h₁),
    by linarith only [hc,h₂,charge_corner B rfl hs]⟩

theorem pair_limit (hs : S ⊆ cloud 6 3) (ha : #A=2 ∨ #A=4) :
    sweep S (vector A) ≤ 16 := by
  apply (winner_bound A rfl hs).1.trans
  exact_mod_cast (six_charge #A (by omega)).2.2.2.1 ha

theorem two_limit (hs : S ⊆ cloud 6 3) (hx : Bounded x) (ha : #A=2 ∨ #A=4)
    {u v : ℚ} (hu : ∀ i ∈ A, x i=u) (hv : ∀ i ∉ A, x i=v) :
    sweep S x ≤ 16 := by
  obtain ⟨B,hb,hc⟩ := level_sweep hs hx (by omega) (by omega) hu hv
  exact hc.trans (pair_limit hs (by omega))

end SymCost
