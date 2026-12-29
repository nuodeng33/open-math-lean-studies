module

public import RankCompetition.TR05.JetTriangleLoad

/-!
The four possible remainders when both slack coordinates are short.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
def Steady (x y q s z e f : ℕ) : Prop :=
  s+1 + e*(2*q-1) + f*(2*q+x+y-2) ≤ (z+1)*q+x*y

/-- A single jet per row, or a second jet adjusted from the neighboring digits. -/
inductive Pattern (c x y q s z : ℕ) : Prop where
  | one (h : ∀ e f, e ≤ 1 → f ≤ 1 →
      (s=0 → e+f=0) → (2*s ≤ c → e+f ≤ 1) →
      e+f ≤ x ∧ Steady x y q s z e f)
  | two (g : ℕ → ℕ → ℕ → ℕ) (w h : ℕ)
      (hc : 4*s ≤ w*c) (hh : 3*s ≤ h*c) (ht : Rule x y q s z g w h)

theorem small_0 (hq : s+12 ≤ q) (hxy : x < y) (hs : 4*s ≤ c)
    (ht : 8*s ≤ x*y) : Pattern c x y q s 0 := by
  by_cases he : s=0
  · apply Pattern.one
    intro e f _ _ hh _
    have := hh he
    unfold Steady
    rw [show e=0 by omega,show f=0 by omega,zero_mul]
    omega
  have hx : 1 ≤ x := by
    by_contra! h
    rw [show x=0 by omega,zero_mul] at ht
    omega
  exact .two _ 1 1 (by omega) (by omega) (rise_ok hq hx hxy (by omega))

theorem small_1 (hq : s+12 ≤ q) (hx : 1 ≤ x) (hxy : x < y)
    (he : x+y+1=c) (hs : 2*s ≤ c)
    (hl : x ≤ 2 → 3*s ≤ c) : Pattern c x y q s 1 := by
  by_cases h : x ≤ 2
  · have hh := hl h
    have ht : s+1 ≤ x*y := by
      have hf := Nat.mul_le_mul_right y hx
      by_cases hh' : y=2
      · omega
      omega
    exact .two _ 2 1 (by omega) (by omega) (edge_ok (by omega) hx hxy ht)
  have hb : s+x+y ≤ x*y+1 := by
    have hx₁ := Nat.mul_le_mul_left (x-3) (show 4 ≤ y by omega)
    have ht := congrArg (fun u => u*y) (show x-3+3=x by omega)
    have hu := congrArg (fun u => u*4) (show x-3+3=x by omega)
    nlinarith only [hx₁,ht,hu,hxy,he,hs,show 3 ≤ x by omega,show 4 ≤ y by omega]
  apply Pattern.one
  intro e f h₀ h₁ _ h₂
  have := h₂ hs
  unfold Steady
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;>
    simp only [zero_mul,one_mul,Nat.reduceAdd] <;> omega

theorem small_2 (hq : s+12 ≤ q) (hx : 1 ≤ x) (hxy : x < y)
    (he : x+y=c) (hs : 3*s ≤ 2*c)
    (hl : x=1 ∨ y ≤ 6 → 2*s ≤ c) : Pattern c x y q s 2 := by
  by_cases h : 2*s ≤ c
  · have hb : x+y ≤ x*y+1 := by nlinarith
    apply Pattern.one
    intro e f h₀ h₁ _ h₂
    have := h₂ h
    unfold Steady
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
      rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;>
      simp only [zero_mul,one_mul,Nat.reduceAdd] <;> omega
  have h₀ : 2 ≤ x ∧ 7 ≤ y := by omega
  have ht : s+x+y ≤ x*y+1 := by
    have hx₁ := Nat.mul_le_mul_left (x-2) h₀.2
    have ht := congrArg (fun u => u*y) (show x-2+2=x by omega)
    have hu := congrArg (fun u => u*7) (show x-2+2=x by omega)
    nlinarith only [hx₁,ht,hu,he,hs,h₀.2,h₀.1]
  exact .two _ 4 2 (by omega) hs (high_ok (by omega) h₀.1 hxy ht)

theorem small_3 (hq : s+12 ≤ q) (hx : 2 ≤ x) (hxy : x < y)
    (he : x+y=c+1) (hs : s<c) : Pattern c x y q s 3 := by
  have hb : 2*(x+y) ≤ x*y+4 := by
    have hx₁ := Nat.mul_le_mul_left (x-2) (show 2 ≤ y by omega)
    have ht := congrArg (fun u => u*y) (show x-2+2=x by omega)
    have hu := congrArg (fun u => u*2) (show x-2+2=x by omega)
    nlinarith only [hx₁,ht,hu]
  apply Pattern.one
  intro e f h₀ h₁ _ _
  unfold Steady
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;>
    simp only [zero_mul,one_mul,Nat.reduceAdd] <;> omega

end RankCompetition.TR05.Jet.Triangle
