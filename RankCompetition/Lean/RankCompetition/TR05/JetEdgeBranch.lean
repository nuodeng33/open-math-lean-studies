module

public import RankCompetition.TR05.JetEdgeTree
public import RankCompetition.TR05.JetEdgeRatio

/-!
The middle interval test supplies either a repeated placement estimate or a direct check at the actual rank bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c : ℕ}
open Twin.Test (height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ}

def Accept (a b c : ℕ) (l : List ℕ) :=
  let s := cap a b c l
  s+upper s c*(a+b-2+height l-1) ≤ prod l*(a*b) ∨
    descend a b c a l s=true ∨ paired a b c l s=true ∨ descend a b c 1 l s=true

theorem select (ha : 2≤a) (hab : a≤b) (hc : a+b-1≤c) (hl : c < a+b-2+height l)
    (h : line a b l=true) :
    let P := width a b c l
    (4≤b ∧ P ≤ a*b*c ∧ a*b*c/P+1 ≤ a*b/2 ∧
        P*(P+l.length*a) ≤ l.length*(a*b*c)) ∨ Accept a b c l := by
  intro P
  rw [line,Bool.or_eq_true] at h
  rcases h with h|h
  · left
    let x := a+b-1
    let d := a+b-2+height l
    have hx : 0<x := by unfold x;omega
    have hp : P=d+c := by unfold P width d;omega
    have hq : a+b+x-2+height l=d+x := by unfold d;omega
    simp only [coarse,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hb,hs⟩,hv⟩ := h
    have hw : P*(P+l.length*a) ≤ l.length*(a*b*c) := by
      rw [hp,← mul_assoc]
      apply transfer hx hc hl.le
      rw [← hq,mul_assoc]
      exact hv
    have hz : 0 < l.length := by
      by_contra! h
      rw [show l.length=0 by omega,zero_mul,zero_mul,add_zero] at hw
      have := Nat.mul_pos (show 0<P by omega) (show 0<P by omega)
      omega
    have he : P ≤ a*b*c := by
      apply Nat.le_of_mul_le_mul_left _ hz
      nlinarith only [hw,Nat.mul_le_mul_left (P*l.length) (show 1≤a by omega),Nat.zero_le (P*P)]
    have h₂ : 2≤a*b := by nlinarith
    exact ⟨hb,he,floor_start h₂ (by omega) (hs.imp_right (fun he => by omega)),hw⟩
  right
  have he := Twin.Check.all h (c-(a+b-1)) (by omega)
  rw [Nat.add_sub_of_le hc] at he
  simp only [one,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with ((h'|h')|h')|h'
  · left
    rw [mass,← mul_assoc (prod l)] at h'
    exact Nat.le_of_mul_le_mul_right h' (by omega)
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  exact .inr (.inr (.inr h'))

end RankCompetition.TR05.Jet.Edge
