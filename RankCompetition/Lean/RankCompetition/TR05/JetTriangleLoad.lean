module

public import RankCompetition.TR05.JetTriangleSize

/-!
Three local assignments of the two jet lengths in each row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
/-- A local rule looks at the previous, current and next digit. The
transition from one output to the next has to fit the receiver. -/
structure Rule (x y q s z : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (w h : ℕ) : Prop where
  bounded : ∀ u e f : ℕ, u ≤ 1 → e ≤ 1 → f ≤ 1 → g u e f + 2 ≤ q
  rows : ∀ i u e f : ℕ, i ≤ 1 → u ≤ 1 → e ≤ 1 → f ≤ 1 →
    i+u+e+f ≤ w → u+e+f ≤ h →
    e+f ≤ x ∧ g i u e + e+f ≤ g u e f + x ∧
    Bill x y q s z e f (g i u e) (g u e f)

def rise (t u e f : ℕ) := t + u + 2*e + f

def edge (t _u e f : ℕ) := t + e + f

def high (t _u e f : ℕ) := t + if e+f=2 then 1 else 0

theorem next_sq (t : ℕ) : (t+1)^2=t^2+2*t+1 ∧ (t+2)^2=t^2+4*t+4 := by
  constructor <;> ring

theorem rise_ok (hq : s+12 ≤ q) (hx : 1 ≤ x) (hxy : x < y)
    (hs : 2*s+6 ≤ x*y) : Rule x y q s 0 (rise ((q+s+1)/2)) 1 1 := by
  let t := (q+s+1)/2
  have ht : q+s ≤ 2*t ∧ 2*t ≤ q+s+1 := by unfold t;omega
  have hm : x+y ≤ x*y+1 := by nlinarith
  constructor
  · intro u e f hu he hf
    unfold rise
    omega
  intro i u e f hi hu he hf hw hh
  have hc := next_sq t
  change e+f ≤ x ∧ rise t i u e + e+f ≤ rise t u e f + x ∧
    Bill x y q s 0 e f (rise t i u e) (rise t u e f)
  have H : (i=0 ∧ u=0 ∧ e=0 ∧ f=0) ∨ (i=1 ∧ u=0 ∧ e=0 ∧ f=0) ∨
      (i=0 ∧ u=1 ∧ e=0 ∧ f=0) ∨ (i=0 ∧ u=0 ∧ e=1 ∧ f=0) ∨
      (i=0 ∧ u=0 ∧ e=0 ∧ f=1) := by omega
  rcases H with H|H|H|H|H <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := H <;>
    simp only [rise,Bill,zero_mul,mul_zero,mul_one,one_mul,Nat.reduceAdd,add_zero] <;>
    omega

theorem edge_ok (hq : s+9 ≤ q) (hx : 1 ≤ x) (hxy : x < y)
    (hs : s+1 ≤ x*y) : Rule x y q s 1 (edge ((q+s+1)/2)) 2 1 := by
  let t := (q+s+1)/2
  have ht : q+s ≤ 2*t ∧ 2*t ≤ q+s+1 := by unfold t;omega
  have hm : x+y ≤ x*y+1 := by nlinarith
  constructor
  · intro u e f hu he hf
    unfold edge
    omega
  intro i u e f hi hu he hf hw hh
  have hc := next_sq t
  change e+f ≤ x ∧ edge t i u e + e+f ≤ edge t u e f + x ∧
    Bill x y q s 1 e f (edge t i u e) (edge t u e f)
  have H : (u=0 ∧ e=0 ∧ f=0) ∨ (u=1 ∧ e=0 ∧ f=0) ∨
      (u=0 ∧ e=1 ∧ f=0) ∨ (u=0 ∧ e=0 ∧ f=1) := by omega
  rcases H with H|H|H|H <;> obtain ⟨rfl,rfl,rfl⟩ := H <;>
    simp only [edge,Bill,zero_mul,one_mul,Nat.reduceAdd,add_zero] <;> omega

theorem high_ok (hq : 6 ≤ q) (hx : 2 ≤ x) (hxy : x < y)
    (hs : s+x+y ≤ x*y+1) : Rule x y q s 2 (high (q/2)) 4 2 := by
  have ht : q ≤ 2*(q/2)+1 ∧ 2*(q/2) ≤ q := by omega
  constructor
  · intro u e f hu he hf
    unfold high
    split <;> omega
  intro i u e f hi hu he hf hw hh
  have hc := next_sq (q/2)
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl <;>
    rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl|rfl <;>
    simp [high,Bill] <;> omega

end RankCompetition.TR05.Jet.Triangle
