module

public import RankCompetition.TR05.JetTerminalNetData

/-!
Natural number bounds in the last strip. Two successive rounding errors
share a residue, so their weighted sum costs strictly less than r.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Last

variable {A B C r H s p : ℕ}

theorem bounds (ha : 4 ≤ A) (hcr : C < r)
    (hbound : r*(A+B+C-2) ≤ A*B*C) (hwide : 3*A ≤ A*B-r)
    (hlast : (A-2)*(A*B-r-A)+2*A ≤ r) :
    ∃ H s p : ℕ, A*B = r+H ∧ H+2 = A+B+s ∧ r = C+p ∧
      0<s ∧ A*(s+2) ≤ H ∧ 2*H ≤ r ∧ H*p ≤ r*s := by
  let H := A*B-r
  let p := r-C
  have he : A*B = r+H := by unfold H; omega
  have hp : r = C+p := by unfold p; omega
  have hd : r*(A+B-2) ≤ H*C := by
    rw [show A+B+C-2 = A+B-2+C by omega, mul_add, he, add_mul] at hbound
    omega
  have hw : 3*A ≤ H := hwide
  have hm : A+B-2 < H := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul_left r ht
    have h₂ := Nat.mul_lt_mul_of_pos_left hcr (by omega : 0 < H)
    rw [mul_comm r H] at h₁
    omega
  let s := H-(A+B-2)
  have hs : H+2 = A+B+s := by unfold s; omega
  have hg : (A-2)*(H-A)+2*A+H+H = A*B+A*(s+2) := by
    calc
      _ = (A-2+2)*(H-A)+4*A := by rw [add_mul]; omega
      _ = A*((H-A)+4) := by rw [show A-2+2=A by omega]; ring
      _ = _ := by rw [show H-A+4=B+(s+2) by omega, mul_add]
  have hl : (A-2)*(H-A)+2*A ≤ r := hlast
  have ht := Nat.mul_le_mul_right (H-A) (show 2 ≤ A-2 by omega)
  refine ⟨H,s,p,he,hs,hp,by unfold s; omega,by omega,by omega,?_⟩
  have h₁ : r*H = r*(A+B-2)+r*s := by
    rw [← mul_add, show A+B-2+s=H by omega]
  have h₂ : r*H = H*C+H*p := by rw [mul_comm r, hp, mul_add]
  omega

theorem charge (hs : 0 < s) (hH : A*(s+2) ≤ H) (hc : H*p ≤ r*s) :
    A*p ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ hs
  have hh : A*s ≤ H := (Nat.mul_le_mul_left A (by omega : s ≤ s+2)).trans hH
  calc
    A*p*s = A*s*p := by ring
    _ ≤ H*p := Nat.mul_le_mul_right _ hh
    _ ≤ r*s := hc

theorem weighted {x y : ℕ} (hx : x < A) (hy : y < A)
    (hp : A*p ≤ r) (hs : A*(s+1) ≤ r) :
    x*(s+1)+y*p < r+y*(s+1) := by
  have hh := Nat.mul_lt_mul_of_pos_right hx (by omega : 0 < s+1)
  rcases le_total p (s+1) with ht | ht
  · have := Nat.mul_le_mul_left y ht
    omega
  have hh' := Nat.mul_le_mul_right (p-(s+1)) hy.le
  have he (t : ℕ) : t*(s+1)+t*(p-(s+1)) = t*p := by
    rw [← mul_add, Nat.add_sub_of_le ht]
  have := he A
  have := he y
  omega

theorem strict {n m x y z : ℕ}
    (ht : A*B = r+H) (hc : H*p ≤ r*s)
    (hp : A*p ≤ r) (hs : A*(s+1) ≤ r)
    (hx : x < A) (hy : y < A)
    (hn₁ : A*n+x = r+y) (hn₂ : A*m+y = r+z) :
    (B-m)*p < n*(s+1) := by
  have h := weighted hx hy hp hs
  have hk : A*(B-m) ≤ H+y := by rw [Nat.mul_sub]; omega
  have hl := Nat.mul_le_mul_right p hk
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  nlinarith only [h, hl, hc, congrArg (fun t => t*(s+1)) hn₁]

theorem width_bounds {n m x y z : ℕ} (hz : z < A) (hx : x < A)
    (ht : A*B = r+H) (hH : A*(s+2) ≤ H) (hr : 2*H ≤ r)
    (hn₁ : A*n+x = r+y) (hn₂ : A*m+y = r+z) (hy : y < A) :
    s+2 ≤ B-m ∧ 2*(B-m) ≤ n+2 := by
  have he : A*m+A*(s+1) < A*B := by
    rw [mul_add, mul_two] at hH
    rw [mul_add A s 1, mul_one]
    omega
  have hw : m+(s+1) < B :=
    Nat.lt_of_mul_lt_mul_left (by rw [mul_add]; exact he : A*(m+(s+1)) < A*B)
  refine ⟨by omega, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a:=A) ?_)⟩
  rw [show A*(2*(B-m)) = 2*(A*B - A*m) by rw [← Nat.mul_sub]; ring,
    show A*(n+2).succ = A*n+3*A by rw [Nat.succ_eq_add_one]; ring]
  omega

end Last

end RankCompetition.TR05.Jet.Terminal
