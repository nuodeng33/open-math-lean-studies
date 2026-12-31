import DefectLiftFamily
import Mathlib.Algebra.Module.Basic

namespace DefectLift
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Weights (r : A →+ B) (m : ℕ) : Prop :=
  ∀ a, r a = 0 → ∃! x, r x = 0 ∧ m • x = a

theorem divisible_lift (r : A →+ B) (m : ℕ) (w : Weights r m)
    (D : B) (W : A) (e : r W = m • D) (ex : ∃ x, r x = D) :
    ∃! x, r x = D ∧ m • x = W := by
  obtain ⟨x,hx⟩ := ex
  have h0 : r (W - m • x) = 0 := by rw [map_sub,map_nsmul,hx,e,sub_self]
  obtain ⟨s,⟨hs,hw⟩,u⟩ := w _ h0
  refine ⟨s+x,⟨by rw [map_add,hs,hx,zero_add],by rw [smul_add,hw,sub_add_cancel]⟩,?_⟩
  rintro t ⟨ht,ht'⟩
  have hh := u (t-x) ⟨by rw [map_sub,hx,ht,sub_self],by rw [smul_sub,ht']⟩
  exact sub_eq_iff_eq_add.mp hh

theorem root_lift {C : Type*} [AddCommGroup C]
    (r : A →+ B) (δ : B →+ C) (m : ℕ) (w : Weights r m)
    (exactness : ∀ b, δ b = 0 ↔ ∃ a, r a = b)
    (tf : ∀ z : C, m • z = 0 → z = 0)
    (D : B) (W : A) (e : r W = m • D) :
    ∃! x, r x = D ∧ m • x = W := by
  have h0 : δ (m • D) = 0 := (exactness _).mpr ⟨W,e⟩
  rw [map_nsmul] at h0
  exact divisible_lift r m w D W e ((exactness _).mp (tf _ h0))

variable {X : Type*} [AddCommGroup X]

theorem recovered (f : X →+ B) (nm : B →+ X)
    (d e r : ℕ) (V K : B) (U : X)
    (pf : nm (f U) = d • U) (sv : nm V = r • U)
    (ad : K = f U + e • V) :
    (d + e*r) • K - f (nm K) = (e * (d + e*r)) • V := by
  have ht : nm K = (d + e*r) • U := by
    rw [ad,map_add,pf,map_nsmul,sv,add_smul,mul_smul]
  rw [ht,map_nsmul,ad,smul_add,← mul_smul,Nat.mul_comm (d+e*r)]
  abel

theorem simultaneous_root {C : Type*} [AddCommGroup C]
    (f : X →+ B) (nm : B →+ X)
    (d e r : ℕ) (V K : B) (U : X)
    (pf : nm (f U) = d • U) (sv : nm V = r • U)
    (ad : K = f U + e • V)
    (res : A →+ B) (δ : B →+ C) (w : Weights res (e*(d+e*r)))
    (exactness : ∀ b, δ b = 0 ↔ ∃ a, res a = b)
    (tf : ∀ z : C, (e*(d+e*r)) • z = 0 → z = 0)
    (L N : A) (l : res L = K) (n : res N = f (nm K)) :
    ∃! x, res x = V ∧ (e*(d+e*r)) • x = (d+e*r) • L - N := by
  apply root_lift res δ _ w exactness tf
  rw [map_sub,map_nsmul,l,n]
  exact recovered f nm d e r V K U pf sv ad

end DefectLift
