module

public import RankCompetition.TR05.BundlePlane

/-!
When the coefficient axis is a largest mode, one explicit inequality
pays for both the top split and the two-row certificates in its tail.
The tail cost here only involves the row test, including both roundings.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {a b c d h M r : ℕ}

theorem div_ceil (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    c*((r-1)/c) < r ∧ r ≤ c*((r-1)/c+1) := by
  have h₁ := Nat.mul_div_le (r-1) c
  have h₂ := Nat.mod_add_div (r-1) c
  have h₃ := Nat.mod_lt (r-1) hc
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem plan_rows (hc : 0 < d) (hh : 0 < h) (hr : 2 ≤ r)
    (ha : r*(d+h) ≤ d*M) (hm : 4*h*(d+h) ≤ M) :
    ∃ q, 2*(d+h)*(q-1) < M ∧ (r+1)/2 ≤ d*q ∧
      (r+1)/2*2 + q*(2*h-1) ≤ M := by
  obtain ⟨ha₁,ha₂⟩ := div_ceil r (2*d) (by omega) (by omega)
  let u := (r-1)/(2*d)
  have hu : 2*(d+h)*u < M := by
    have he := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha₁ (show 0 < d+h by omega)) ha
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    unfold u
    convert he using 1
    ring
  have hk : (r+1)/2*2*(d+h) ≤ d*M + (d+h) := by
    have ht := Nat.mul_le_mul_right (d+h) (show (r+1)/2 * 2 ≤ r+1 by omega)
    rw [Nat.add_mul,one_mul] at ht
    omega
  refine ⟨u+1,by simpa only [Nat.add_sub_cancel] using hu,?_,?_⟩
  · rw [mul_assoc] at ha₂
    unfold u
    omega
  apply le_of_mul_le_mul_left _ (show 0 < 2*(d+h) by omega)
  have hl := Nat.mul_le_mul_right (2*h-1) hu.le
  obtain ⟨x,hx⟩ : ∃ x : ℕ, h = x+1 := ⟨h-1,by omega⟩
  rw [hx,show 2*(x+1)-1 = 2*x+1 by omega] at hl ⊢
  rw [hx] at hk hm
  nlinarith only [hl,hm,hk]

theorem plane_round (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : a ≤ c) (hc' : b ≤ c) (hd : c ≤ d)
    (he : h+3 = a+b+c) (hu : 4*h*(d+h) ≤ a*b*c) :
    ∃ m t, 0 < m ∧ 2*m ≤ c ∧ 2*t ≤ a ∧ 2*t ≤ b ∧
      t*(h+1) ≤ a*b ∧ a*b*c ≤ 2*(d+h)*(m*t) := by
  let t := (a*b)/(h+1)
  let m := c/2
  have ht : t*(h+1) ≤ a*b := Nat.div_mul_le_self _ _
  have ht' : a*b ≤ t*(h+1) + h := by
    have hh := Nat.mod_add_div (a*b) (h+1)
    rw [mul_comm (h+1)] at hh
    have hm := Nat.mod_lt (a*b) (show 0 < h+1 by omega)
    unfold t
    omega
  have hm : 2*m ≤ c ∧ c ≤ 2*m+1 := by unfold m;omega
  refine ⟨m,t,by omega,hm.1,?_,?_,ht,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < b by omega)
    exact (show 2*t*b ≤ t*(h+1) by rw [mul_comm 2,mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)).trans ht
  · apply le_of_mul_le_mul_right _ (show 0 < a by omega)
    rw [mul_comm a b] at ht
    exact (show 2*t*a ≤ t*(h+1) by rw [mul_comm 2,mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)).trans ht
  have hab : a*b ≤ d*h := Nat.mul_le_mul (by omega) (by omega)
  have hm₁ := Nat.mul_le_mul_right (a*b) hm.2
  have hm₂ := Nat.mul_le_mul_left (2*m) ht'
  have hm₃ := Nat.mul_le_mul_right h (show 2*m ≤ d by omega)
  have hl : a*b*c ≤ 2*m*t*(h+1) + 2*d*h := by
    nlinarith only [hab,hm₁,hm₂,hm₃]
  apply le_of_mul_le_mul_right _ (show 0 < h+1 by omega)
  have hv := Nat.mul_le_mul_right (d+h) hl
  have hw : (d-1)*(4*h*(d+h)) ≤ (d-1)*(a*b*c) := Nat.mul_le_mul_left (d-1) hu
  obtain ⟨v,rfl⟩ : ∃ v : ℕ, d = v+2 := ⟨d-2,by omega⟩
  rw [show v+2-1=v+1 by omega] at hw
  have hx := Nat.zero_le (v*h*(v+2+h))
  nlinarith only [hv,hw,hx]

end RankCompetition.TR05.Bundles
