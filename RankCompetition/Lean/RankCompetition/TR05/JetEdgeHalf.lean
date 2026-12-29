module

public import RankCompetition.TR05.JetTwinPlain

/-!
For every last dimension past the triangle, start at half the product of the first two.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

variable {a b c j l w u t r q k z : ℕ}
open Twin.Check

theorem lane_half (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : b+a-1 ≤ c) (hr : r=a*b/2) (hu : 1≤u)
    (hv : 2*t ≤ b+1) (hit : u+t ≤ b) :
    lane b c r u t = true := by
  simp only [lane,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨hit,?_⟩
  have ht : t ≤ r := by have := Nat.mul_le_mul_right b ha;omega
  let x := b-t
  let y := x-1
  have hh : x+t=b ∧ y+1=x := by unfold y x;omega
  have he : 2*r ≤ a*b := by omega
  have hv' : r+1 ≤ b+a*x := by
    nlinarith only [he,ha,hab,Nat.mul_le_mul_left a (show b≤2*x+1 by omega)]
  calc
    _ ≤ (r-t)+y^2 := Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _
    _ ≤ x*(y+a) := by
      nlinarith only [hh.1,hh.2,hv',Nat.sub_add_cancel ht,
        congrArg (fun v => v*y) hh.2,congrArg (fun v => v*v) hh.2]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem half (ha : 2≤a) (hab : a ≤ b) (hb : 4≤b) (hc : b+a-1 ≤ c) :
    plain b c a (a*b/2) = true := by
  let r := a*b/2
  let q := b/2
  have he : r/a=q := by
    unfold r q
    rw [Nat.div_div_eq_div_mul,mul_comm a b,Nat.mul_div_mul_right _ _ (by omega : 0<a)]
  have hr : a<r := by have := Nat.mul_le_mul_left a hb;unfold r;omega
  have h₁ : 2≤q ∧ 2*q≤b ∧ b≤2*q+1 := by unfold q;omega
  have h₂ : r%a+a*q=r := he ▸ Nat.mod_add_div r a
  have h₃ : 2*(r%a) ≤ a := by
    nlinarith only [h₂,Nat.mul_le_mul_left a h₁.2.2,show 2*r≤a*b by unfold r;omega]
  have h₄ : r%a ≠ 0 → b=2*q+1 := by
    intro ht
    by_contra! hy
    nlinarith only [h₂,show 2*r≤a*b by unfold r;omega,
      congrArg (a*·) (show b=2*q by omega),show 1≤r%a by omega]
  change plain b c a r = true
  simp only [plain,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,he]
  refine ⟨⟨⟨ha,hr⟩,lane_half ha hab hc rfl (by omega) (by omega) (by omega)⟩,?_⟩
  by_cases ht : r%a=0
  · exact Or.inl ht
  right
  have := h₄ ht
  exact ⟨⟨lane_half ha hab hc rfl (by omega) (by omega) (by omega),
    lane_half ha hab hc rfl (by omega) (by omega) (by omega)⟩,.inl h₃⟩

end RankCompetition.TR05.Jet.Edge
