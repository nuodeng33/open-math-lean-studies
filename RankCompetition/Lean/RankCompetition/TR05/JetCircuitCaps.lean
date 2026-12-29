module

public import RankCompetition.TR05.JetCircuitRoutes
import Mathlib.Tactic.Linarith

/-! Capacity inequalities for the three residue classes. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Circuit.EqualRows

variable {n q s r : ℕ}

theorem zero_high (hq : 3 ≤ q) (hn : n = 3*q) (hr : r = n*q+s)
    (hs : s+2 ≤ q ∨ (q = 3 ∧ s = 2)) :
    r - (q+1) + (if q = 3 then 0 else (q-1-1)^2) ≤ (n-(q+1))*(n-(q+1)) := by
  by_cases h : q = 3
  · have : s ≤ 2 := by omega
    simp only [h,↓reduceIte]
    subst q n
    omega
  simp only [h,↓reduceIte]
  have hs' : s+2 ≤ q := by omega
  have h1 : r - (q+1) + (q+1) = r := Nat.sub_add_cancel (by nlinarith)
  have h2 : q-1-1+2 = q := by omega
  have h3 : n-(q+1)+1 = 2*q := by omega
  nlinarith

theorem zero_low (hq : 3 ≤ q) (hn : n = 3*q) (hr : r = n*q+s)
    (hs : s ≤ q) :
    r-q+q^2 ≤ (n-q)*(n-q) ∧
    r-q+(q-1)^2 + (if q = 3 then (q-1)^2 else 2*(q-1)) ≤ (n-q)*(n-q) := by
  have h1 : r-q+q = r := Nat.sub_add_cancel (by nlinarith)
  have h2 : q-1+1 = q := by omega
  have h3 : n-q = 2*q := by omega
  constructor
  · nlinarith
  · split
    · subst q n
      omega
    · nlinarith

theorem one_high (hq : 2 ≤ q) (hn : n = 3*q+1) (hr : r = n*q+s)
    (hs : s ≤ 2*q) :
    r - (q+1) + (q-1)^2 ≤ (n-(q+1))*(n-(q+1)) := by
  have h1 : r - (q+1) + (q+1) = r := Nat.sub_add_cancel (by nlinarith)
  have h2 : q-1+1 = q := by omega
  have h3 : n-(q+1) = 2*q := by omega
  nlinarith

theorem one_low (hq : 2 ≤ q) (hn : n = 3*q+1) (hr : r = n*q+s)
    (hs : s ≤ 2*q) :
    r-q+q^2+2*q ≤ (n-q)*(n-q) := by
  have h1 : r-q+q = r := Nat.sub_add_cancel (by nlinarith)
  have h2 : n-q = 2*q+1 := by omega
  nlinarith

theorem two_caps (hq : 1 ≤ q) (hn : n = 3*q+2) (hr : r = n*q+s)
    (hs : s ≤ n) :
    r - (q+1) + q^2 ≤ (n-(q+1))*(n-(q+1)) ∧
    r - q + q^2 ≤ (n-q)*(n-q) := by
  have h1 : r - (q+1) + (q+1) = r := Nat.sub_add_cancel (by nlinarith)
  have h2 : r-q+q = r := Nat.sub_add_cancel (by nlinarith)
  have h3 : n-(q+1) = 2*q+1 := by omega
  have h4 : n-q = 2*q+2 := by omega
  constructor <;> nlinarith

end RankCompetition.TR05.Jet.Circuit.EqualRows
