module

public import LogRank.MeasuredMenu

/-! Explicit costs for a projected multiplication space. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Measurement

open ProductGrowth
variable {r g H K : ℕ} {X : Type} [Fintype X] {U S : Space X}

def price (H : ℕ) := 256*H^5
def degree (r g H : ℕ) := kernelPower r g (price H)*(r*2)

theorem degree_bound (hr : height r ≤ H) (hg : g ≤ H) :
    degree r g H + 1 ≤ 2^(34*H^2) := by
  have hh := (height_pos r).trans_le hr
  have hr' : r+1 ≤ 2^H :=
    (lt_two_height r).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hh' : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hh
  have hk : 2*price H ≤ 2^(14*H) := by
    calc
      _ = 2^9 * H^5 := by unfold price; ring
      _ ≤ 2^9 * (2^H)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(9+H*5) := by rw [← pow_mul,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 4*(r+1)+1 ≤ 2^(4*H) := by
    calc
      _ ≤ 2^3*2^H := by omega
      _ = 2^(3+H) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : kernelPower r g (price H) ≤ 2^(31*H^2) := by
    unfold kernelPower
    apply (Nat.mul_le_mul (Nat.mul_le_mul hk hr') (Nat.pow_le_pow_left hx (4*g))).trans
    rw [← pow_mul,← pow_add,← pow_add]
    have hhx : 4*H*(4*g) ≤ 16*H^2 :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hg)).trans_eq (by ring)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : degree r g H ≤ 2^(33*H^2) := by
    refine (Nat.mul_le_mul hm (Nat.mul_le_mul_right 2 ((Nat.le_succ r).trans hr'))).trans ?_
    rw [← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.add_le_add_right hl 1).trans
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

theorem add_constant (hh : dim (U*S) ≤ K*dim S) :
    dim ((U ⊔ 1)*S) ≤ (K+1)*dim S := by
  rw [Submodule.sup_mul,one_mul,Nat.succ_mul]
  exact (dim_sup _ _).trans (Nat.add_le_add_right hh _)

theorem small_degree (hr : height r ≤ H) (hg : g ≤ H)
    (hK : K ≤ H) (hp : 0 < dim S) (hs : dim S ≤ 2^(H^2)) (hh : dim (U*S) ≤ K*dim S) :
    ∃ a ∈ S, a ≠ 0 ∧ dim (pull (Subtype.val : ↥(supp a) → X) (U ⊔ 1) ^
      degree r g H) < 2^price H := by
  have h := (height_pos r).trans_le hr
  have ha : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ h
  have hu := add_constant hh
  have hv : dim ((U ⊔ 1)*S) < 2^(3*H^2) := by
    have hb : K+1 ≤ 2^H := (Nat.succ_le_succ hK).trans Nat.lt_two_pow_self
    apply (hu.trans (Nat.mul_le_mul hb hs)).trans_lt
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a,h₁,h₂,h₃⟩ := all_orders hp (Nat.succ_pos _) hu hv
  refine ⟨a,h₁,h₂,(h₃ _).trans_lt ?_⟩
  have he : (K+1)*(3*H^2) ≤ 6*H^3 :=
    (Nat.mul_le_mul_right _ (show K+1 ≤ 2*H by omega)).trans_eq (by ring)
  have hn := (Nat.pow_le_pow_left (degree_bound hr hg) _).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) he)
  apply (Nat.mul_le_mul hn hs).trans_lt
  rw [← pow_mul,← pow_add,show 34*H^2*(6*H^3) = 204*H^5 by ring]
  have hh' := Nat.pow_le_pow_right h (by decide : 2 ≤ 5)
  apply Nat.pow_lt_pow_right (by decide)
  unfold price
  omega

end LogRank.Measurement
