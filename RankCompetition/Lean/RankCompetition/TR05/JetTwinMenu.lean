module

public import RankCompetition.TR05.JetTwinPlain
public import RankCompetition.TR05.JetTwinCases
public import RankCompetition.TR05.JetDuoShiftProduce

/-!
Kernels check the selected allocations; an invalid integer witness does not establish any geometric assertion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

namespace Check

def Placed (a b n r : ℕ) := Scheduled a b n r ∨ Duo.Allocated a b n r

def Either (a b r : ℕ) : Prop :=
  Placed b b a r ∨ (b ≤ a+4 ∧ Placed a b b r)

def top (a b : ℕ) : ℕ := b*b*a/(b+b+a-2)

def slim (a b q : ℕ) : Bool :=
  let L := min ((q-2)/2) (b-(2*q+3))
  decide (3 ≤ a) && decide (4 ≤ q) && decide (2*q+3+L ≤ b) &&
    decide (2*L+2 ≤ q) && decide (b+b-2 < (L+1)*(q-2-L))

theorem sound_slim (h : slim a b (top a b/a) = true) :
    Duo.Allocated b b a (top a b) := by
  simp only [slim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hq⟩,hw⟩,hl⟩,h⟩ := h
  refine Duo.Narrow.fill (q:=top a b/a)
    ⟨hq,le_rfl,hw,hl,h,ha,Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.succ_mul]
  exact Nat.lt_div_mul_add (by omega : 0<a)

def listed (a b : ℕ) : Bool :=
  (a==6 && (b==7 || b==8 || b==10)) || (a==9 && b==11)

theorem sound_listed (h : listed a b = true) :
    Scheduled b b a (top a b) := by
  simp only [listed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨rfl,h⟩|⟨rfl,rfl⟩)
  · rcases h with (rfl|rfl)|rfl
    · exact solve6_7
    · exact solve6_8
    exact solve6_10
  exact solve9_11

def test (a b z : ℕ) :=
  let r := top a b
  if z=0 then plain b b a r || slim a b (r/a)
  else if z=1 then decide (b ≤ a+4) && plain a b b r
  else if z=2 then listed a b
  else if z%2=0 then relay b b a r (z/4) (z/2%2+1)
  else decide (b ≤ a+4) && relay a b b r (z/4) (z/2%2+1)

theorem sound_test {z : ℕ} (h : test a b z = true) : Either a b (top a b) := by
  unfold test at h
  dsimp only at h
  split at h
  · exact Or.inl ((Bool.or_eq_true_iff.mp h).imp sound_plain sound_slim)
  split at h
  · exact Or.inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
      Or.inl (sound_plain (Bool.and_eq_true_iff.mp h).2)⟩
  split at h
  · exact Or.inl (Or.inl (sound_listed h))
  split at h
  · exact Or.inl (Or.inr (sound_relay h))
  exact Or.inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
    Or.inr (sound_relay (Bool.and_eq_true_iff.mp h).2)⟩

end Check

end RankCompetition.TR05.Jet.Twin
