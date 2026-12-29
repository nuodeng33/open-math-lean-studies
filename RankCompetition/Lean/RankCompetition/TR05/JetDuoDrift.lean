module

public import RankCompetition.TR05.JetDuoData

/-!
A cyclic fractional allocation in which differences of integer parts lose no room.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
variable {u v k l m x y : ℕ}

def carry (c h q k l : ℕ) := ((2*q-1)*k + (h-2*q)*l)/c

theorem carry_bound (hq : 1 ≤ q) (hh : 2*q ≤ h) (hk : k < c) (hl : l < c) :
    carry c h q k l ≤ h := by
  have hu := Nat.mul_le_mul_left (2*q-1) hk.le
  have hv := Nat.mul_le_mul_left (h-2*q) hl.le
  have hx := Nat.mul_le_mul_right c (show 2*q-1+(h-2*q) ≤ h by omega)
  unfold carry
  exact Nat.div_le_of_le_mul (by rw [mul_comm];nlinarith only [hu,hv,hx])

theorem account (hq : 1 ≤ q) (hh : 2*q ≤ h) (hc : 0 < c)
    (hr : q*c ≤ r) (ha : r*(h+c) ≤ a*b*c)
    (he : c*u+k = r+l) (hf : c*v+l = r+m) :
    r+q+(2*q-1)*u+(h-2*q)*v+carry c h q k l ≤ a*b+carry c h q l m := by
  let w := (2*q-1)*l + (h-2*q)*m
  have hdist : (2*q-1)+(h-2*q)+1=h := by omega
  have he' := congrArg (fun t => (2*q-1)*t) he
  have hf' := congrArg (fun t => (h-2*q)*t) hf
  have heq : c*(r+q+(2*q-1)*u+(h-2*q)*v) + ((2*q-1)*k+(h-2*q)*l) ≤ a*b*c + w := by
    unfold w
    nlinarith only [he',hf',hr,ha,congrArg (fun t => r*t) hdist]
  have hu : c*carry c h q k l ≤ _ := Nat.mul_div_le _ _
  have hw : w < c*carry c h q l m + c := by
    have ht := Nat.mod_lt w hc
    have hs := Nat.mod_add_div w c
    change w < c*(w/c)+c
    omega
  suffices c*(r+q+(2*q-1)*u+(h-2*q)*v+carry c h q k l) < c*(a*b+carry c h q l m+1) from
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
  nlinarith only [heq,hu,hw]

theorem pay (hq : 4 ≤ q) (ha : v ≤ a) (hb : v ≤ b)
    (hh : h+2 = a+b) (hu : u=q ∨ u=q+1) (hv : v=q ∨ v=q+1)
    (ht : 2*q ≤ h)
    (h₁ : r+q+(2*q-1)*u+(h-2*q)*v+x ≤ a*b+y)
    (h₂ : l^2 ≤ x) (h₃ : y ≤ m^2+(q-2)) :
    r + ((u-1)^2+1) + l^2 ≤ (a-v)*(b-v)+v + m^2 := by
  have h₄ : (u-1)^2+1+q*q+q = (2*q-1)*u + 2 := by
    have he : u*u+q*q+q=2*q*u+u := by rcases hu with rfl|rfl <;> ring
    have he' : u-1+1=u := by omega
    have hs : 2*q-1+1=2*q := by omega
    nlinarith only [he,he',congrArg (fun w => w*w) he',congrArg (fun w => w*u) hs]
  have h₅ : (a-v)*(b-v)+v+(h-2*q)*v+q*q+q=a*b := by
    have ha' := congrArg (fun t => t*(b-v)) (Nat.add_sub_of_le ha)
    have hb' := congrArg (fun t => a*t) (Nat.add_sub_of_le hb)
    have hb'' := congrArg (fun t => v*t) (Nat.add_sub_of_le hb)
    have ht' := congrArg (fun t => t*v) (Nat.add_sub_of_le ht)
    have hh' := congrArg (fun t => t*v) hh
    have hv' : v*v+q*q+q=2*q*v+v := by rcases hv with rfl|rfl <;> ring
    nlinarith only [ha',hb',hb'',ht',hh',hv']
  omega

end RankCompetition.TR05.Jet.Duo
