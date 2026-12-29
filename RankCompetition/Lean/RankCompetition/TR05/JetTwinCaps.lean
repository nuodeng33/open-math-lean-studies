module

public import RankCompetition.TR05.JetTwinQuarters

/-!
Match longer rows to shorter rows when at most half the rows are long.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

theorem spare_one (hp : 1 ≤ p) (ha : 2*p+1=a) (hs : 4*s ≤ a) :
    a+s ≤ p^2+2 := by
  by_cases h : p=1
  · subst p;omega
  have hl : 2 ≤ p := by omega
  nlinarith [Nat.mul_le_mul_left (p-2) hl, Nat.sub_add_cancel hl,
    congrArg (fun z => z*p) (Nat.sub_add_cancel hl)]

theorem spare_three (ha : 2 ≤ a) (he : 2*p=a+1) (hs : 4*s ≤ 3*a) :
    a+s ≤ p^2+1 := by
  have hl : 2 ≤ p := by omega
  nlinarith [Nat.mul_le_mul_left (p-2) hl, Nat.sub_add_cancel hl,
    congrArg (fun z => z*p) (Nat.sub_add_cancel hl)]

theorem caps (ha : 2 ≤ a) (hq : 2 ≤ q) (hp : 2*p+2 = a+t)
    (ht : t<4) (hs : 4*s ≤ a*t) (hb : b = 2*q+p) :
    a*q+s+(q-1)^2 ≤ (b-q)^2+q ∧
    (0<s → 2*q+1 ≤ b ∧ a*q+s+q^2 ≤ (b-q)^2+q ∧
      a*q+s+(q-1)^2 ≤ (b-(q+1))^2+(q+1)) ∧
    (a < 2*s → 2*(q+1) ≤ b ∧ a*q+s+q^2 ≤ (b-(q+1))^2+(q+1)) := by
  have he : b-q=q+p := by omega
  have hf : b-(q+1)=q-1+p := by omega
  have hg : q-1+1=q := by omega
  have hu : s<a := by have := Nat.mul_le_mul_left a (by omega : t ≤ 3);omega
  have h₀ : 0 < s → 1 ≤ t := by
    intro h
    by_contra! hh
    rw [show t=0 by omega,mul_zero] at hs
    omega
  have h₁ : 0 < s → a+s ≤ p^2+2 := by
    intro h
    have ht' := h₀ h
    rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with h|h|h
    · subst t
      exact spare_one (by omega) (by omega) (by omega)
    · subst t
      have := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
      nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
    · subst t
      have := spare_three ha (by omega : 2*p=a+1) (s:=s) (by omega)
      omega
  rw [he,hf]
  have eq := congrArg (fun z => z*q) hp
  have eq' := congrArg (fun z => z*z) hg
  have eq'' := congrArg (fun z => p*z) hg
  constructor
  · by_cases h : s=0
    · subst s;nlinarith
    have := h₁ (by omega)
    have := Nat.mul_le_mul_left q (h₀ (by omega))
    nlinarith
  constructor
  · intro hx
    have := h₁ hx
    have ht' := h₀ hx
    have := Nat.mul_le_mul_left q ht'
    exact ⟨by omega,by nlinarith,by nlinarith⟩
  intro hx
  have ht' : t=3 := by
    by_contra! h
    have := Nat.mul_le_mul_left a (show t ≤ 2 by omega)
    omega
  subst t
  have := spare_three ha (by omega : 2*p=a+1) (s:=s) (by omega)
  exact ⟨by omega,by nlinarith⟩

end RankCompetition.TR05.Jet.Twin
