module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Exact floors for two equal long axes, with the third axis allowed to be fixed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

/-- An additive remainder of less than one quarter leaves the integer
rank unchanged, including when the main term is an integer. -/
theorem quarters (ha : 2 ≤ a) (hw : a*(a-2)^2 < 2*b+a-2) (hb : a ≤ b) :
    ∃ q p t s, 4*q+t = 2*b-(a-2) ∧ b = 2*q+p ∧ 2*p+2=a+t ∧
      t < 4 ∧ 4*s ≤ a*t ∧ s<a ∧ b*b*a/(b+b+a-2)=a*q+s := by
  let q := (2*b-(a-2))/4
  let t := (2*b-(a-2))%4
  let p := b-2*q
  let s := a*t/4
  have he : 4*q+t=2*b-(a-2) := by unfold q t;omega
  have ht : t<4 := by unfold t;omega
  have hs : 4*s ≤ a*t ∧ a*t < 4*s+4 := by unfold s;omega
  have hr : s<a := by have := Nat.mul_le_mul_left a (by omega : t ≤ 3); omega
  refine ⟨q,p,t,s,he,by unfold p;omega,by unfold p;omega,ht,hs.1,hr,?_⟩
  let D := b+b+a-2
  have hx : D = 2*b+(a-2) := by unfold D;omega
  have hu : 4*q+t+(a-2)=2*b := by omega
  have id : 4*(b*b*a) = (a*(4*q+t))*D + a*(a-2)^2 := by
    rw [hx]
    nlinarith only [congrArg (fun z => a*z*(2*b+(a-2))) hu]
  have hlo : (a*q+s)*D ≤ b*b*a := by
    nlinarith only [id,Nat.mul_le_mul_right D hs.1, Nat.zero_le (a*(a-2)^2)]
  have hhi : b*b*a < (a*q+s+1)*D := by
    have h : a*(a-2)^2 < D := by rw [hx];omega
    nlinarith only [id,Nat.mul_le_mul_right D (show a*t+1 ≤ 4*s+4 by omega),h]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0<D by omega)).mpr hhi))
    ((Nat.le_div_iff_mul_le (by omega : 0<D)).mpr hlo)

end RankCompetition.TR05.Jet.Twin
