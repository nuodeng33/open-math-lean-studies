module

public import RankCompetition.TR05.JetCopiesCount

/-!
The numerical test supplies a large surplus of dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Replicate

open Duo
variable {a b c q R h u k v M : ℕ}

theorem forced (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : R*(a+b+c-2) ≤ a*b*c) (hD : Large a b c R (R/c)) :
    24*c^2 ≤ a*b*c := by
  have hx : R/c*(a+b+c-2) ≤ a*b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<c)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self R c)).trans hr
  have ht := hD.min
  have hb := tripled ha hab hbc ht hx
  have hw := hD.width
  have hm := hD.margin
  have hz : 24 ≤ R/c := by
    by_contra! h
    have hl : 2 ≤ R/c-2 := by omega
    have hv : R/c-2 ≤ 21 := by omega
    have he := Nat.mul_le_mul_left (R/c-2-2) hv
    have hy : (R/c-2)^2 ≤ 23*(R/c-2)-42 := by
      have h₁ := congrArg (fun z => z*(R/c-2)) (Nat.sub_add_cancel hl)
      have h₂ := congrArg (fun z => z*21) (Nat.sub_add_cancel hl)
      have h₃ : (R/c-2)^2+42 ≤ 23*(R/c-2) := by nlinarith only [h₁,h₂,he]
      omega
    omega
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul hz (by omega : c ≤ a+b+c-2)).trans hx)

end RankCompetition.TR05.Jet.Replicate
