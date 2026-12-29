module

public import RankCompetition.TR05.JetCopiesCount

/-!
For short remaining axes, the large-volume bound takes over from the repeated construction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

variable {D u v h k w : ℕ} {g : Fin m → ℕ} {T : Finset (Fin m)}

theorem small_width (ha : 2 ≤ a) (hz : a ≤ 17) (hb : 2048 ≤ b)
    (h : 8*u ≤ b) (hv : w ≤ 3) (hx : 5 ≤ w*a) :
    let P := b+b+a-2+u
    P ≤ b*b*a ∧ P*(P+w*a) ≤ w*(b*b*a) := by
  intro P
  have H₁ : 5*(P+w*a) ≤ 11*b := by
    have := Nat.mul_le_mul hv hz
    unfold P
    omega
  have H₂ : 5*P ≤ 11*b := by omega
  have H₃ : P+P ≤ 5*b := by omega
  constructor
  · have hm := Nat.mul_le_mul_left b (show 5 ≤ b by omega)
    have hh := Nat.mul_le_mul_left (b*b) ha
    nlinarith only [H₃,hm,hh,Nat.zero_le (b*b*a)]
  have h₁ := Nat.mul_le_mul H₂ H₁
  nlinarith only [h₁,Nat.mul_le_mul_left (b*b) hx,Nat.zero_le (b*b)]

theorem pair_estimate {q : ℕ} (hn : ∀ i ∈ T, 2 ≤ g i) (hm : ∀ i ∈ T, g i ≤ q+1) :
    (∑ i ∈ T, (g i-1))^2 ≤ 2*(∏ i ∈ T, g i) + q*(∑ i ∈ T, (g i-1)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h₁ := ih (fun j hj => hn j (mem_insert_of_mem hj)) (fun j hj => hm j (mem_insert_of_mem hj))
    rw [prod_insert hi,sum_insert hi]
    have h₀ := Replicate.at_least (n:=g) (T:=T)
      (fun j hj => le_trans (by decide : 1 ≤ 2) (hn j (mem_insert_of_mem hj)))
    have hu := hn i (mem_insert_self _ _)
    have hv := hm i (mem_insert_self _ _)
    nlinarith only [h₁,Nat.mul_le_mul_left (g i-1) h₀,
      Nat.mul_le_mul_left (g i-1) (show g i-1 ≤ q by omega),
      congrArg (fun z => z*(∏ j ∈ T,g j)) (show g i-1+1 = g i by omega), Nat.zero_le (g i-1)]

theorem quadratic (hn : ∀ i ∈ T, 2 ≤ g i) (hm : ∀ i ∈ T, g i ≤ 17) :
    (∑ i ∈ T, (g i-1))^2 ≤ 2*(∏ i ∈ T, g i) + 16*(∑ i ∈ T, (g i-1)) :=
  pair_estimate (q:=16) hn hm

theorem many (ha : 2 ≤ a) (hz : a ≤ 17) (hb : 2048 ≤ b)
    (hu : b < 8*u) (hD : u^2 ≤ 2*D+16*u) :
    (b+b+a-2+u)^2*b ≤ D*(b*b*a) := by
  have h₁ : b+b+a-2+u ≤ 18*u := by omega
  have h₂ : u^2 ≤ 3*D := by
    have hx : 48*u ≤ u^2 := by nlinarith [show 48 ≤ u by omega]
    omega
  have h₃ : (b+b+a-2+u)^2 ≤ D*(b*a) := by
    have hv := Nat.pow_le_pow_left h₁ 2
    have hw := Nat.mul_le_mul_left D (Nat.mul_le_mul hb ha)
    nlinarith only [hv,hw,h₂,Nat.zero_le D]
  nlinarith only [Nat.mul_le_mul_right b h₃]

end RankCompetition.TR05.Jet.Twin
