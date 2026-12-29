module

public import RankCompetition.TR05.JetTrianglePack

/-!
An interval of three or more spare positions on the longer axis permits the variable square allocation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
open Duo
variable (D : Sizes a b c q r x y s)
include D

theorem Sizes.wave (hq : 4 ≤ q) (hm : 4*(a+b-2) ≤ (q-2)^2)
    (ht : Nat.sqrt (a+b-2)+3 ≤ y) : Allocated a b c r := by
  let h := a+b-2
  have ha := D.first
  have hb := D.second
  have hc := D.pos
  have hs := D.xy
  have hh : 2*q ≤ h := by unfold h;omega
  have he : h+2=a+b := by unfold h;omega
  have hd : r*(h+c) ≤ a*b*c := by rw [show h+c=a+b+c-2 by omega];exact D.budget
  let f := turn D.pos
  let u (i : Fin c) := carry c h q (residue r (f i)) (residue r (f (f i)))
  have hu (i) : u i ≤ h :=
    carry_bound (by omega) hh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hw (i) := allowance hq hm (show u i ≤ a+b-2 from hu i)
  apply D.pack (by omega) (fun i => Nat.sqrt (u i)) (fun i => by have := (hw i).2.2;omega)
  intro i
  constructor
  · apply Duo.pay (u:=q+bit r (f i)) (v:=q+bit r (f (f i))) (a:=a) (b:=b) hq (by have := small (r:=r) (f (f i));omega)
      (by have := small (r:=r) (f (f i));omega)
      he (load_cases q r (f i)) (load_cases q r (f (f i))) hh _
      (hw i).1 (hw (f i)).2.1
    exact account (by omega) hh (by omega) D.lo hd (Duo.step D.pos D.lo D.hi (f i))
      (Duo.step D.pos D.lo D.hi (f (f i)))
  left
  have hl := small (r:=r) (f i)
  have hv := small (r:=r) (f (f i))
  have hy : Nat.sqrt (u i) ≤ Nat.sqrt (a+b-2) := Nat.sqrt_le_sqrt (hu i)
  change _+(q+bit r (f i))+(q+bit r (f (f i))) ≤ b
  omega

theorem Sizes.length : a+b ≤ 6*(q+1) := by
  have hc := D.pos
  have ho := D.order
  have he := D.width
  have hl := D.lt
  have hh : (a+b)*(a+b+c-2) ≤ 6*(a*b) := by
    have h₁ := Nat.mul_le_mul_left (a+b) (show a+b+c-2 ≤ 2*a+b by omega)
    have h₂ := Nat.mul_le_mul_left (b-a) (show b ≤ 2*a by omega)
    have h₃ := congrArg (fun t => t*a) (show b-a+a=b by omega)
    have h₄ := congrArg (fun t => t*b) (show b-a+a=b by omega)
    nlinarith only [h₁,h₂,h₃,h₄]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < a+b+c-2)
  rw [mul_assoc 6]
  exact hh.trans (Nat.mul_le_mul_left _ D.floor.le)

theorem Sizes.large_y (hq : 240 ≤ q) (hy : q < 7*y) : Allocated a b c r := by
  have hh := D.length
  have ha := D.first
  have hb := D.second
  have hc := D.xy
  apply D.wave (by omega)
  · have ht : 235 ≤ q-2 := by omega
    rw [sq]
    have := Nat.mul_le_mul_left (q-2) ht
    omega
  have hz := Nat.sqrt_le (a+b-2)
  by_contra! he
  let u := Nat.sqrt (a+b-2)
  have hu : y ≤ u+2 := by unfold u;omega
  have hw : 33 ≤ u := by omega
  have hv := Nat.mul_le_mul_left u hw
  have h : u*u ≤ a+b-2 := hz
  omega

end RankCompetition.TR05.Jet.Triangle
