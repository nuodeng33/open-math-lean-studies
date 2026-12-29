module

public import RankCompetition.TR05.JetEdgeFloor

/-!
The half-product ceiling can be maintained whenever a middle dimension is at least eleven.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge.Balance

variable {a b c j l w u t r q k z : ℕ}
variable {M P D h v : ℕ}

theorem base (ha : 3≤a) (hb : 11≤b) : 2*(3*a+b-3) ≤ a*b+1 := by
  have h : (a-2)*(b-6) ≥ 5 := le_trans (by decide : 5≤1*5) (Nat.mul_le_mul (by omega) (by omega))
  have he := Nat.sub_add_cancel (show 2≤a by omega)
  have ht := Nat.sub_add_cancel (show 6≤b by omega)
  nlinarith only [h,he,ht,congrArg (fun y => y*b) he,congrArg (fun y => (a-2)*y) ht,
    show 3*a+b-3+3=3*a+b by omega]

theorem spare (ha : 3≤a) (hb : 11≤b) (hd : 1≤D)
    (hc : c+4 ≤ 2*a+b+D+v) :
    2*(c+D*a) ≤ (v+1)*(D*(a*b)+1) := by
  have h₀ := base ha hb
  have h₁ : 2*(a+1) ≤ a*b := by nlinarith
  have h₂ : 2 ≤ D*(a*b)+1 := by nlinarith [Nat.mul_le_mul_right (a*b) hd]
  have h₃ := Nat.sub_add_cancel hd
  nlinarith only [h₀,hc,Nat.mul_le_mul_left v h₂,Nat.mul_le_mul_left (D-1) h₁,h₃,
    congrArg (fun y => y*a) h₃,congrArg (fun y => y*(a*b)) h₃,
    show 3*a+b-3+3=3*a+b by omega]

theorem cost (ha : 3≤a) (hb : 11≤b) (hd : 1≤D)
    (hh : h=v+j-1) (hj' : j≤a)
    (ht : c=a+b-2+u) (hx : v+1≤D) (hw : h≤u) :
    ((D*(a*b)+1)/2)*(h+(a+b+c-3)) + D*a ≤ D*(a*b*c) := by
  let l := u-h
  let P := h+(a+b+c-3)
  have he : 2*c=P+(l+1) := by unfold P l;omega
  have hs := spare ha hb hd (by unfold l;omega : c+4 ≤ 2*a+b+D+l)
  have hn : 2*((D*(a*b)+1)/2) ≤ D*(a*b)+1 := by omega
  change ((D*(a*b)+1)/2)*P + D*a ≤ D*(a*b*c)
  nlinarith only [hs,he,Nat.mul_le_mul_right P hn,
    congrArg (fun y => y*(D*(a*b))) he]

theorem grow_length :
    (j*D*(a*b)+1)/2 ≤ j*((D*(a*b)+1)/2) := by
  have h : D*(a*b) ≤ 2*((D*(a*b)+1)/2) := by omega
  have h' := Nat.mul_le_mul_left j h
  rw [← mul_assoc,mul_left_comm j] at h'
  omega

end RankCompetition.TR05.Jet.Edge.Balance
