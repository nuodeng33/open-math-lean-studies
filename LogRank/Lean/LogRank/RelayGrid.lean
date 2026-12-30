module

public import LogRank.RelayGridLists

/-! A common address escaping the two adaptive lists on an arbitrary
large rectangle. No independence is required after restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayGrid

open Finset Grid Signal FourTree LogRank.Positive

variable {X Y I J : Type} {T n s b K : ℕ}

private theorem mean_add [Fintype I] (g h : I → ℝ) :
    avg (fun i => g i + h i) = avg g + avg h := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

private theorem escape [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (w : I → J → Fin s → Bool) (A : I → Finset (Fin s → Bool))
    (B : J → Finset (Fin s → Bool)) {p : ℝ}
    (ha : avg (fun i => avg (fun j => if w i j ∈ A i then (1:ℝ) else 0)) ≤ p)
    (hb : avg (fun j => avg (fun i => if w i j ∈ B j then (1:ℝ) else 0)) ≤ p)
    (hp : 2*p < 1) : ∃ i j, w i j ∉ A i ∧ w i j ∉ B j := by
  by_contra! hn
  let a (i : I) (j : J) := if w i j ∈ A i then (1:ℝ) else 0
  let c (i : I) (j : J) := if w i j ∈ B j then (1:ℝ) else 0
  have h (i : I) (j : J) : (1:ℝ) ≤ a i j + c i j := by
    by_cases h₀ : w i j ∈ A i
    · unfold a c
      rw [ite_eq_left h₀]
      split <;> norm_num
    simp [a,c,h₀,hn i j h₀]
  have hi := avg_le fun i => avg_le (h i)
  simp only [avg_const,mean_add] at hi
  rw [avg_comm c] at hi
  exact hp.not_ge (hi.trans ((add_le_add ha hb).trans_eq (two_mul p).symm))

theorem address_price (hn : 1 ≤ n) (hs : 66*n ≤ s) (hK : K ≤ 2^(8*n)) :
    2 * ((K:ℝ) * (2^(2*n) * (7/8:ℝ)^s)) < 1 := by
  have h₁ : (2:ℝ) * K * 2^(2*n) ≤ (2:ℝ)^(11*n) := by
    calc
      _ ≤ (2:ℝ)^1 * 2^(8*n) * 2^(2*n) := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hK) (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (7/8:ℝ)^s ≤ ((7/8:ℝ)^6)^(11*n) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [← mul_assoc,← mul_assoc]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_lt
  rw [← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem avoid_of_price {f : X → Y → Bool}
    (hT : 4 ≤ T) (he : Even T)
    (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T)
    (hb : b ≤ n*T) (hp : 2 * ((K:ℝ) * (2^(2*n) * (7/8:ℝ)^s)) < 1)
    {U : Finset (Fin s → X)} {V : Finset (Fin s → Y)}
    (hU : Fintype.card (Fin s → X) ≤ 2^b * U.card)
    (hV : Fintype.card (Fin s → Y) ≤ 2^b * V.card)
    {A : (Fin s → X) → Finset (Fin s → Bool)}
    {B : (Fin s → Y) → Finset (Fin s → Bool)}
    (hA : ∀ x ∈ U, (A x).card ≤ K) (hB : ∀ y ∈ V, (B y).card ≤ K) :
    ∃ x ∈ U, ∃ y ∈ V, addr f x y ∉ A x ∧ addr f x y ∉ B y := by
  have hu : Fintype.card (Fin s → X) ≤ 2^b * Fintype.card ↥U := by simpa using hU
  have hv : Fintype.card (Fin s → Y) ≤ 2^b * Fintype.card ↥V := by simpa using hV
  let _ : Nonempty ↥U := Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  let _ : Nonempty ↥V := Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  have ha := list_bound hT he hM hb (fun x : ↥U => x.val) (fun y : ↥V => y.val)
    Subtype.val_injective Subtype.val_injective hu hv (fun x => A x.val)
    (fun x => hA x.val x.property)
  have hm : (2:ℝ)^(T*T) * ParityGrid.moment (fun y x => f x y) T ≤ 2^T := by
    rw [← panel_of_sign,panel_swap (fun x y => sign (f x y))]
    exact hM
  have hc := list_bound hT he hm hb (fun y : ↥V => y.val) (fun x : ↥U => x.val)
    Subtype.val_injective Subtype.val_injective hv hu (fun y => B y.val)
    (fun y => hB y.val y.property)
  obtain ⟨x,y,h⟩ := escape (fun (x : ↥U) (y : ↥V) => addr f x.val y.val)
    (fun x => A x.val) (fun y => B y.val) ha hc hp
  exact ⟨x.val,x.property,y.val,y.property,h⟩

theorem avoid {f : X → Y → Bool}
    (hT : 4 ≤ T) (he : Even T)
    (hM : (2:ℝ)^(T*T) * ParityGrid.moment f T ≤ 2^T)
    (hn : 1 ≤ n) (hs : 256*n ≤ s) (hb : b ≤ n*T) (hK : K ≤ 2^(8*n))
    {U : Finset (Fin s → X)} {V : Finset (Fin s → Y)}
    (hU : Fintype.card (Fin s → X) ≤ 2^b * U.card)
    (hV : Fintype.card (Fin s → Y) ≤ 2^b * V.card)
    {A : (Fin s → X) → Finset (Fin s → Bool)}
    {B : (Fin s → Y) → Finset (Fin s → Bool)}
    (hA : ∀ x ∈ U, (A x).card ≤ K) (hB : ∀ y ∈ V, (B y).card ≤ K) :
    ∃ x ∈ U, ∃ y ∈ V, addr f x y ∉ A x ∧ addr f x y ∉ B y :=
  avoid_of_price hT he hM hb (address_price hn (by omega) hK) hU hV hA hB

end LogRank.RelayGrid
