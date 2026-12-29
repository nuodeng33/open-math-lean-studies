module

public import RankCompetition.TR05.JetTriangleSpecial
public import RankCompetition.TR05.JetTrianglePacked
public import RankCompetition.TR05.JetTwinMenu

/-!
A finite choice of verified allocations, including both orientations of shorter axes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo Twin.Check

/-- A bound on the middle coordinate is retained whenever a longer row list
is used. The last branch is a direct mixed rank test. -/
def Choice (a b c r : ℕ) : Prop :=
  Placed a b c r ∨ (a ≤ c+4 ∧ (Placed c b a r ∨ Placed c a b r)) ∨
    (a=8 ∧ b=9 ∧ c=8 ∧ r=25)

def trial (a b c r t : ℕ) : Bool :=
  if t=0 then plain a b c r else relay a b c r (t/64) (t%64)

theorem trial_ok (h : trial a b c r t = true) : Placed a b c r := by
  unfold trial at h
  split at h
  · exact Or.inl (sound_plain h)
  exact Or.inr (sound_relay h)

def prescribed (a b c q r s k : ℕ) : Bool :=
  if k%4=0 then runs a b c q r s (k/4)
  else if k%4=1 then trial a b c r (k/4)
  else decide (a ≤ c+4) &&
    (if k%4=2 then trial c b a r (k/4) else trial c a b r (k/4))

def smooth (a b c q r s x y : ℕ) : Bool :=
  let L := min ((q-2)/2) (x-3)
  let h := a+b-2
  plain a b c r ||
    (decide (4 ≤ q) && decide (3+L ≤ x) && decide (2*L+2 ≤ q) && decide (h < (L+1)*(q-2-L))) ||
    (decide (4 ≤ q) && decide (4*h ≤ (q-2)^2) && decide (h < (y-2)^2)) ||
    (decide (3≤q) && (x+y+2==c) && decide (s+12≤q) && decide (4*s≤c) && decide (8*s≤x*y)) ||
    (decide (3≤q) && (x+y+1==c) && decide (s+9≤q) && decide (3*s≤c) &&
      decide (1≤x) && decide (s+1≤x*y)) ||
    (decide (6≤q) && (x+y==c) && decide (2≤x) && decide (3*s≤2*c) && decide (s+x+y≤x*y+1))

def rare (a b c r : ℕ) := smallCase a b c r || (a==8 && b==9 && c==8 && r==25)

variable (D : Sizes a b c q r x y s)

theorem ordinary (h : Feasible a b c r) : Choice a b c r :=
  Or.inl (h.imp_left sound_plain)

theorem rare_ok (hr : rare a b c r = true) : Choice a b c r := by
  simp only [rare,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hr
  rcases hr with hr|⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  · exact .inl (.inl (selected hr))
  exact .inr (.inr ⟨h₁,h₂,h₃,h₄⟩)

include D

theorem Sizes.fixed (h : prescribed a b c q r s k = true) : Choice a b c r := by
  unfold prescribed at h
  split at h
  · exact .inl (.inr (D.run h))
  split at h
  · exact .inl (trial_ok h)
  obtain ⟨ha,h⟩ := Bool.and_eq_true_iff.mp h
  refine .inr (.inl ⟨of_decide_eq_true ha,?_⟩)
  split at h
  · exact .inl (trial_ok h)
  exact .inr (trial_ok h)

theorem Sizes.smooth_ok (h : smooth a b c q r s x y = true) : Choice a b c r := by
  have hx := D.xy
  simp only [smooth,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  apply ordinary
  rcases h with ((((h|⟨⟨⟨hq,hw⟩,hl⟩,hm⟩)|⟨⟨hq,hm⟩,hs⟩)|⟨⟨⟨⟨hq,he⟩,h₀⟩,h₁⟩,h₂⟩)|
    ⟨⟨⟨⟨⟨hq,he⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩)|⟨⟨⟨⟨hq,he⟩,h₀⟩,h₁⟩,h₂⟩
  · exact .inl h
  · exact D.narrow hq hw hl hm
  · have ht := Nat.sqrt_le (a+b-2)
    have hv : Nat.sqrt (a+b-2) < y-2 := by
      by_contra! hu
      have h := Nat.pow_le_pow_left hu 2
      rw [sq (Nat.sqrt _)] at h
      omega
    exact .inr (D.wave hq hm (by omega))
  · exact D.route hq (z:=0) (by omega) (small_0 h₀ hx h₁ h₂)
  · exact D.route hq (z:=1) (by omega)
      (.two _ 2 1 (by omega) (by omega) (edge_ok h₀ h₂ hx h₃))
  exact D.route (z:=2) (by omega) (by omega)
    (.two _ 4 2 (by omega) h₁ (high_ok hq h₀ hx h₂))

end RankCompetition.TR05.Jet.Triangle
