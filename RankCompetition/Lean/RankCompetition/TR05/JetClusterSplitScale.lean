module

public import RankCompetition.TR05.JetClusterSplitReady

/-!
A direct bound in the original dimensions and its specialization to the next layer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split

theorem quadratic (hp : 0 < a+b+c-2) (hs : 20*(a+b+c-2) ≤ a*b)
    (hh : 2*(a+b-3)*(a+b+c-2)^2 ≤ (a*b)^2) : Enough a b c := by
  let P := a+b+c-2
  let q := a*b/P
  apply scaled ((Nat.le_div_iff_mul_le hp).mpr hs) _ le_rfl
  have ht : a*b < (q+1)*P := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hp
  have hx := hh.trans (Nat.pow_le_pow_left ht.le 2)
  rw [mul_pow] at hx
  exact Nat.le_of_mul_le_mul_right hx (pow_pos hp 2)

theorem middle (ha : 80 ≤ a) (hab : a ≤ b) (hb : b ≤ 6*a) (hc : c ≤ a+b) :
    Enough a b c := by
  have ht : (a+b)^3 ≤ 10*a*b^2 := by
    have h₀ : 0 ≤ (6*(a:ℤ)-b)*b*(b-a) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h₁ : 0 ≤ (a:ℤ)^2*(3*b-a) := mul_nonneg (sq_nonneg _) (by omega)
    have h₂ : ((a:ℤ)+b)^3 ≤ 10*a*b^2 := by linarith only [h₀,h₁]
    exact_mod_cast h₂
  apply quadratic (by omega)
  · have := Nat.mul_le_mul_right b ha
    omega
  have htop : (a+b+c-2)^2 ≤ (2*(a+b))^2 := Nat.pow_le_pow_left (by omega) 2
  calc
    _ ≤ 2*(a+b)*(2*(a+b))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) htop
    _ = 8*(a+b)^3 := by ring
    _ ≤ 8*(10*a*b^2) := Nat.mul_le_mul_left _ ht
    _ = 80*(a*b^2) := by ring
    _ ≤ a*(a*b^2) := Nat.mul_le_mul_right _ ha
    _ = (a*b)^2 := by ring

end Split

end Cluster

end RankCompetition.TR05.Jet
