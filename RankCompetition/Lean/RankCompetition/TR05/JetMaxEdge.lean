module

public import RankCompetition.TR05.JetPlaneCorner

/-!
The corner bound pays for rounding up the number of active pairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {a b c r D e : ℕ}

theorem lower_edge (ha : 4 ≤ a) (hbc : b ≤ c) (hc : 16 ≤ c)
    (hd : D+3 = a+b+2*c) : 2*(a*b*c) ≤ (a-1)*(c-1)*D := by
  have h₀ : 8*b*c ≤ 3*(c-1)*D := by
    obtain ⟨v,hv⟩ : ∃ v, c=v+16 := ⟨c-16,by omega⟩
    have hc' : c-1+1=c := by omega
    have h : 8*c*c ≤ 3*(c-1)*(3*c+1) := by
      rw [hv,show v+16-1=v+15 by omega]; ring_nf; omega
    have hx := Nat.mul_le_mul_left (5*c+3) hbc
    have hm := Nat.mul_le_mul_left (3*(c-1)) (show b+2*c+1 ≤ D by omega)
    nlinarith only [h,hx,hm,congrArg (fun w => w*b) hc',congrArg (fun w => w*c) hc']
  have hx : 3*a ≤ 4*(a-1) := by omega
  have hy := Nat.mul_le_mul_right ((c-1)*D) hx
  nlinarith only [hy,Nat.mul_le_mul_left a h₀]

theorem rounded_cost (ha : 4 ≤ a) (hb : a ≤ b) (hbc : b ≤ c) (hc : 16 ≤ c)
    (hd : D+3 = a+b+2*c) (he : e+2 = a+b) :
    a*b*c*((c-1)+e)+D*e*(c-1) ≤ D*(a*b)*(c-1) := by
  have h := corners (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ)) (by omega) (by omega)
    (by omega) (by omega)
  have hd' : (D:ℤ) = a+b+2*(c:ℤ)-3 := by omega
  have he' : (e:ℤ) = a+b-(2:ℤ) := by omega
  refine Int.ofNat_le.mp ?_
  push_cast
  rw [hd',he',show ((c-1:ℕ):ℤ)=(c:ℤ)-1 by omega]
  unfold slack at h
  linarith only [h]

theorem pair_estimate (ha : 4 ≤ a) (hb : a ≤ b) (hbc : b ≤ c) (hc : 16 ≤ c)
    (hd : D+3 = a+b+2*c) (he : e+2 = a+b) (hr : 0 < r) (hw : (r-1)*D < a*b*c) :
    ∃ u, 2*u ≤ a ∧ r ≤ c/2*(2*u) ∧ r+u*e ≤ a*b := by
  let u := (r-1)/(2*(c/2))+1
  have hs : (u-1)*(2*(c/2)) ≤ r-1 := Nat.div_mul_le_self _ _
  have hu : 0 < u := Nat.succ_pos _
  have h₁ : r ≤ c/2*(2*u) := by
    have ht := Nat.mod_lt (r-1) (by omega : 0 < 2*(c/2))
    have h := Nat.mod_add_div (r-1) (2*(c/2))
    have h' : c/2*(2*u) = 2*(c/2)*((r-1)/(2*(c/2)))+2*(c/2) := by unfold u;ring
    omega
  have hl : (u-1)*(c-1)*D < a*b*c := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (by omega : c-1 ≤ 2*(c/2))).trans hs)) hw
  have h₂ : 2*u ≤ a := by
    have hx := lower_edge ha hbc hc hd
    by_contra! hh
    have hh' : a-1 ≤ 2*(u-1) := by omega
    nlinarith only [hl,hx,Nat.mul_le_mul_right ((c-1)*D) hh']
  refine ⟨u,h₂,h₁,?_⟩
  have hy := rounded_cost ha hb hbc hc hd he
  have hz := Nat.mul_le_mul_right e hl.le
  have hd' : (r-1+u*e)*D*(c-1) < a*b*D*(c-1) := by
    have hm := Nat.mul_lt_mul_of_pos_right hw (by omega : 0 < c-1)
    have hq : u-1+1=u := by omega
    nlinarith only [hm,hz,hy,congrArg (fun w => w*e*D*(c-1)) hq]
  have hy' := (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hd'))
  omega

end RankCompetition.TR05.Jet.MaxAxis
